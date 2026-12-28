import Consequences
import Layer

/-! Deterministic parts of the rank transfer, over the binary field. -/
noncomputable section
namespace LocalRank.Transfer
open Finset LocalRank.Layer

section Rows
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The origin, all padding unit vectors and one point per row of D. -/
def anchors (D : ι → ι → F) (pads : ι → κ → F)
    (c : F) (b : ι → F) (g : κ → F) : Prop :=
  c = 0 ∧ (∀ j, c + dot (unitVec j) g = 0) ∧
    ∀ i, c + dot (D i) b + dot (pads i) g = 0

theorem anchors_iff (D : ι → ι → F) (pads : ι → κ → F)
    (c : F) (b : ι → F) (g : κ → F) :
    anchors D pads c b g ↔ c = 0 ∧ g = 0 ∧ ∀ i, dot (D i) b = 0 := by
  constructor
  · rintro ⟨rfl,unit,rows⟩
    have h : g = 0 := funext fun j => by simpa using unit j
    subst g
    exact ⟨rfl,rfl,by simpa [dot] using rows⟩
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨rfl,by simp,by simpa [dot] using h⟩

theorem simultaneous (D : τ → ι → ι → F) (pads : τ → ι → κ → F) :
    (∀ (c : τ → F) (b : τ → ι → F) (g : τ → κ → F), (∀ t, anchors (D t) (pads t) (c t) (b t) (g t)) →
       c = 0 ∧ b = 0 ∧ g = 0) ↔
    ∀ t x, (∀ i, dot (D t i) x = 0) → x = 0 := by
  classical
  constructor
  · intro h t x hx
    let b : τ → ι → F := fun u => if u = t then x else 0
    have hz : ∀ u, anchors (D u) (pads u) 0 (b u) 0 := by
      intro u
      rw [anchors_iff]
      refine ⟨rfl,rfl,?_⟩
      by_cases e : u = t
      · subst u
        simpa [b] using hx
      · simp [b,e,dot]
    simpa [b] using congrFun (h 0 b 0 hz).2.1 t
  · intro h c b g van
    simp only [anchors_iff] at van
    exact ⟨funext fun t => (van t).1,funext fun t => h t _ (van t).2.2,
      funext fun t => (van t).2.1⟩
end Rows

section Lift
variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

private theorem self_cancel (x : V) : x + x = 0 := by
  have h := congrArg (fun a : F => a • x) (twice 1)
  simpa [add_smul] using h

private theorem eq_of_sum (x y : V) : x + y = 0 ↔ x = y := by
  exact ⟨fun h => add_right_cancel (h.trans (self_cancel y).symm),
    fun h => h.symm ▸ self_cancel x⟩

variable (A B : V →ₗ[F] V) (C E : U →ₗ[F] V) (R S : V ≃ₗ[F] V)
    (Q : (U × V × V) ≃ₗ[F] (U × V × V))

/-- A row-partitioned embedding after a common change of variables. -/
def lift : (U × V × V) →ₗ[F] (U × V × V) :=
  let u := (LinearMap.fst F U (V × V)).comp Q.toLinearMap
  let v := (LinearMap.snd F U (V × V)).comp Q.toLinearMap
  let x := (LinearMap.fst F V V).comp v
  let y := (LinearMap.snd F V V).comp v
  u.prod (((C.comp u) + R.toLinearMap.comp (x + A.comp y)).prod
    (E.comp u + S.toLinearMap.comp (x + B.comp y)))

set_option maxHeartbeats 800000 in
theorem lift_kernel (z : U × V × V) :
    lift A B C E R S Q z = 0 ↔
    (Q z).1 = 0 ∧ (Q z).2.1 = A (Q z).2.2 ∧
      (A+B) (Q z).2.2 = 0 := by
  change ((Q z).1, C (Q z).1 + R ((Q z).2.1 + A (Q z).2.2),
    E (Q z).1 + S ((Q z).2.1 + B (Q z).2.2)) = (0,0,0) ↔ _
  simp only [Prod.mk.injEq, LinearMap.add_apply]
  by_cases h : (Q z).1 = 0
  · simp only [h, map_zero, zero_add, true_and, R.map_eq_zero_iff,
        S.map_eq_zero_iff, eq_of_sum]
    exact ⟨fun p => ⟨p.1,p.1.symm.trans p.2⟩, fun p => ⟨p.1,p.1.trans p.2⟩⟩
  · simp [h]

set_option maxHeartbeats 800000 in
theorem lift_dimension :
    Module.finrank F (LinearMap.ker (lift A B C E R S Q)) =
    Module.finrank F (LinearMap.ker (A+B)) := by
  let f : LinearMap.ker (lift A B C E R S Q) →ₗ[F] LinearMap.ker (A+B) :=
    { toFun := fun z => ⟨(Q z.val).2.2, ((lift_kernel A B C E R S Q z.val).mp z.property).2.2⟩
      map_add' := by intros; apply Subtype.ext; simp
      map_smul' := by intros; apply Subtype.ext; simp }
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      have eq : (Q x.val).2.2 = (Q y.val).2.2 := congrArg Subtype.val he
      have hx := (lift_kernel A B C E R S Q _).mp x.property
      have hy := (lift_kernel A B C E R S Q _).mp y.property
      apply Subtype.ext
      apply Q.injective
      exact Prod.ext (hx.1.trans hy.1.symm) (Prod.ext
        (hx.2.1.trans ((congrArg A eq).trans hy.2.1.symm)) eq)
    · intro y
      let z := Q.symm (0,A y.val,y.val)
      have hz : lift A B C E R S Q z = 0 := by
        rw [lift_kernel]
        simp [z,y.property]
      refine ⟨⟨z,hz⟩,?_⟩
      apply Subtype.ext
      change (Q z).2.2 = y.val
      simp [z]
  exact (LinearEquiv.ofBijective f bij).finrank_eq

end Lift
end LocalRank.Transfer

namespace LocalRank.Transfer
open Finset

/-- A lower mixed moment and the sum of the two first moments suffice to
find one coloring with both exclusive classes large. -/
theorem owners {ι R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset ι) (a b : ι → R) (t : R) (ht : 0 ≤ t)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (gap : t * (∑ i ∈ s, (a i + b i)) < ∑ i ∈ s, a i * b i) :
    ∃ i ∈ s, t ≤ a i ∧ t ≤ b i := by
  by_contra h
  apply (not_le.mpr gap)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases h1 : t ≤ a i
  · have h2 : b i ≤ t := le_of_not_ge fun h2 => h ⟨i,hi,h1,h2⟩
    exact (mul_le_mul_of_nonneg_left h2 (ha i hi)).trans
      ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hb i hi)) ht))
  · exact (mul_le_mul_of_nonneg_right (le_of_not_ge h1) (hb i hi)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ha i hi)) ht)

/-- The two-row gadget used when a layer has only one private slot per party. -/
theorem two_rows (a b : Bool) (x y : F) :
    ((if a then x+y else x) = 0 ∧ (if b then x+y else y) = 0) ↔
    (if a && b then x = y else x = 0 ∧ y = 0) := by
  cases a <;> cases b <;> simp [eq_of_sum] <;> aesop

/-- In a triangular system the values at zero diagonal positions determine a
solution uniquely. This proves uniqueness, without asserting existence. -/
theorem triangular_unique {n : ℕ} (d : Fin n → F)
    (tail : Fin n → (Fin n → F) → F) (x y : Fin n → F)
    (dep : ∀ i, (∀ j, j < i → x j = y j) → tail i x = tail i y)
    (hx : ∀ i, d i * x i + tail i x = 0)
    (hy : ∀ i, d i * y i + tail i y = 0)
    (agree : ∀ i, d i = 0 → x i = y i) : x = y := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases z : d i = 0
    · exact agree i z
    have h := (hx i).trans (hy i).symm
    rw [dep i ih] at h
    exact mul_left_cancel₀ z (add_right_cancel h)

end LocalRank.Transfer
