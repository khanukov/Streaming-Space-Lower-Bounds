import Transfer

/-! The signed block lift of §2 and the single exceptional block in §3.2.
The field can have arbitrary characteristic. The triangular lemma takes the
aggregate blocks strictly before and after the exceptional layer as invertible.
The choice of layers and the probabilistic statements are outside this module. -/

noncomputable section
namespace LocalRank.FieldTransfer

variable {K U V W : Type} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

section Lift
variable (A B : V →ₗ[K] V) (C E : U →ₗ[K] V) (R S : V ≃ₗ[K] V)
    (G : (U × V × V) ≃ₗ[K] (U × V × V))

/-- The two private row blocks have opposite signs in the last column. -/
def signedLift : (U × V × V) →ₗ[K] (U × V × V) :=
  let u := (LinearMap.fst K U (V × V)).comp G.toLinearMap
  let v := (LinearMap.snd K U (V × V)).comp G.toLinearMap
  let x := (LinearMap.fst K V V).comp v
  let y := (LinearMap.snd K V V).comp v
  u.prod (((C.comp u) + R.toLinearMap.comp (x + A.comp y)).prod
    (E.comp u + S.toLinearMap.comp (x - B.comp y)))

private theorem signed_eq (x a b : V) :
    x + a = 0 ∧ x - b = 0 ↔ x = -a ∧ a + b = 0 := by
  rw [sub_eq_zero]
  constructor
  · rintro ⟨h, e⟩
    subst b
    exact ⟨add_right_cancel (h.trans (neg_add_cancel a).symm), (add_comm a x).trans h⟩
  · rintro ⟨e, h⟩
    subst x
    exact ⟨neg_add_cancel a, add_left_cancel ((add_neg_cancel a).trans h.symm)⟩

set_option maxHeartbeats 800000 in
theorem signed_kernel (z : U × V × V) :
    signedLift A B C E R S G z = 0 ↔
    (G z).1 = 0 ∧ (G z).2.1 = -(A (G z).2.2) ∧
      (A + B) (G z).2.2 = 0 := by
  change ((G z).1, C (G z).1 + R ((G z).2.1 + A (G z).2.2),
    E (G z).1 + S ((G z).2.1 - B (G z).2.2)) = (0,0,0) ↔ _
  simp only [Prod.mk.injEq, LinearMap.add_apply]
  by_cases h : (G z).1 = 0
  · simp only [h, map_zero, zero_add, true_and, R.map_eq_zero_iff, S.map_eq_zero_iff]
    exact signed_eq _ _ _
  · simp [h]

set_option maxHeartbeats 800000 in
theorem signed_dimension :
    Module.finrank K (LinearMap.ker (signedLift A B C E R S G)) =
    Module.finrank K (LinearMap.ker (A + B)) := by
  let f : LinearMap.ker (signedLift A B C E R S G) →ₗ[K] LinearMap.ker (A + B) :=
    { toFun := fun z => ⟨(G z.val).2.2, ((signed_kernel A B C E R S G _).mp z.property).2.2⟩
      map_add' := by intros; apply Subtype.ext; simp
      map_smul' := by intros; apply Subtype.ext; simp }
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      have eq : (G x.val).2.2 = (G y.val).2.2 := congrArg Subtype.val he
      have hx := (signed_kernel A B C E R S G _).mp x.property
      have hy := (signed_kernel A B C E R S G _).mp y.property
      apply Subtype.ext
      apply G.injective
      exact Prod.ext (hx.1.trans hy.1.symm) (Prod.ext
        (hx.2.1.trans ((congrArg (fun v => -(A v)) eq).trans hy.2.1.symm)) eq)
    · intro y
      let z := G.symm (0, -(A y.val), y.val)
      have hz : signedLift A B C E R S G z = 0 := by
        rw [signed_kernel]
        simp [z, y.property]
      refine ⟨⟨z,hz⟩,?_⟩
      apply Subtype.ext
      change (G z).2.2 = y.val
      simp [z]
  exact (LinearEquiv.ofBijective f bij).finrank_eq

end Lift

section Triangular
variable (P : U ≃ₗ[K] U) (B : V →ₗ[K] U) (C : W →ₗ[K] U)
    (D : V →ₗ[K] V) (E : W →ₗ[K] V) (R : W ≃ₗ[K] W)

/-- A block triangular operator on the earlier, exceptional and later layers. -/
def triangular : (U × V × W) →ₗ[K] (U × V × W) :=
  let u := LinearMap.fst K U (V × W)
  let pair := LinearMap.snd K U (V × W)
  let v := (LinearMap.fst K V W).comp pair
  let w := (LinearMap.snd K V W).comp pair
  ((P.toLinearMap.comp u + B.comp v) + C.comp w).prod
    ((D.comp v + E.comp w).prod (R.toLinearMap.comp w))

set_option maxHeartbeats 800000 in
theorem triangular_kernel (z : U × V × W) :
    triangular P B C D E R z = 0 ↔
    P z.1 + B z.2.1 = 0 ∧ D z.2.1 = 0 ∧ z.2.2 = 0 := by
  change (P z.1 + B z.2.1 + C z.2.2, D z.2.1 + E z.2.2, R z.2.2) = (0,0,0) ↔ _
  simp only [Prod.mk.injEq, R.map_eq_zero_iff]
  by_cases h : z.2.2 = 0 <;> simp [h]

set_option maxHeartbeats 800000 in
theorem triangular_dimension :
    Module.finrank K (LinearMap.ker (triangular P B C D E R)) =
    Module.finrank K (LinearMap.ker D) := by
  let f : LinearMap.ker (triangular P B C D E R) →ₗ[K] LinearMap.ker D :=
    { toFun := fun z => ⟨z.val.2.1, ((triangular_kernel P B C D E R _).mp z.property).2.1⟩
      map_add' := by intros; apply Subtype.ext; simp
      map_smul' := by intros; apply Subtype.ext; simp }
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      have hv : x.val.2.1 = y.val.2.1 := congrArg Subtype.val he
      have hx := (triangular_kernel P B C D E R _).mp x.property
      have hy := (triangular_kernel P B C D E R _).mp y.property
      have hu : P x.val.1 + B y.val.2.1 = P y.val.1 + B y.val.2.1 := by
        rw [← hv, hx.1, hv, hy.1]
      apply Subtype.ext
      exact Prod.ext (P.injective (add_right_cancel hu))
        (Prod.ext hv (hx.2.2.trans hy.2.2.symm))
    · intro y
      let z : U × V × W := (P.symm (-(B y.val)), y.val, 0)
      have hz : triangular P B C D E R z = 0 := by
        rw [triangular_kernel]
        simp [z, y.property]
      refine ⟨⟨z,hz⟩,?_⟩
      apply Subtype.ext
      rfl
  exact (LinearEquiv.ofBijective f bij).finrank_eq
end Triangular
end LocalRank.FieldTransfer
