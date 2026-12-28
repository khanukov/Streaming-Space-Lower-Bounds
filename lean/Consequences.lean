import LocalRank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Kernel dimensions, balance and exact immunity for the two local encodings. -/
noncomputable section
namespace LocalRank
open Finset
open scoped Classical
variable {α ι : Type} [DecidableEq α] [Fintype α] {d : ℕ}

/-- Bounded-degree coefficient vectors vanishing on a given set of rows. -/
def space (d : ℕ) (U : Finset α → Prop) : Submodule F (Finset α → F) where
  carrier := {c | Bound d c ∧ ∀ x, U x → eval c x = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun x _ => by simp [eval]⟩
  add_mem' := by
    intro c e hc he
    change Bound d c ∧ _ at hc
    change Bound d e ∧ _ at he
    constructor
    · intro x hx
      simp [hc.1 x hx, he.1 x hx]
    · intro x hx
      simp only [eval, Pi.add_apply, sum_add_distrib]
      exact (congrArg₂ (· + ·) (hc.2 x hx) (he.2 x hx)).trans (zero_add _)
  smul_mem' := by
    intro a c hc
    change Bound d c ∧ _ at hc
    constructor
    · intro x hx
      simp [hc.1 x hx]
    · intro x hx
      simp only [eval, Pi.smul_apply, smul_eq_mul, ← mul_sum]
      exact (congrArg (a * ·) (hc.2 x hx)).trans (mul_zero _)

def nullity (d : ℕ) (U : Finset α → Prop) := Module.finrank F (space d U)

omit [Fintype α] [DecidableEq α] in
theorem mem_space {U : Finset α → Prop} {c : Finset α → F} :
    c ∈ space d U ↔ Bound d c ∧ ∀ x, U x → eval c x = 0 := Iff.rfl

omit [Fintype α] in
/-- Every allowed coordinate assignment extends uniquely by zero. -/
theorem free_dimension [Fintype ι] (U : Finset α → Prop) (f : ι → Finset α)
    (inj : Function.Injective f)
    (desc : ∀ c : Finset α → F, c ∈ space d U ↔
      ∀ x, c x ≠ 0 → ∃ i, x = f i) :
    nullity d U = Fintype.card ι := by
  let p : space d U →ₗ[F] (ι → F) :=
    { toFun := fun c i => c.val (f i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have bij : Function.Bijective p := by
    constructor
    · intro x y e
      apply Subtype.ext
      funext z
      by_cases h : ∃ i, z = f i
      · obtain ⟨i,rfl⟩ := h
        exact congrFun e i
      · have hz (v : space d U) : v.val z = 0 := by
          by_contra ne
          exact h ((desc _).mp v.property z ne)
        rw [hz x,hz y]
    · intro w
      let c := Function.extend f w (fun _ => 0)
      have hc : c ∈ space d U := by
        apply (desc c).mpr
        intro x ne
        by_contra h
        exact ne (Function.extend_apply' w _ x (fun ⟨i,hi⟩ => h ⟨i,hi.symm⟩))
      exact ⟨⟨c,hc⟩, funext (fun i => inj.extend_apply w (fun _ => 0) i)⟩
  exact (LinearEquiv.ofBijective p bij).finrank_eq.trans (Module.finrank_fintype_fun_eq_card F)

def opp (U : Finset α → Prop) : Finset α → Prop := fun x => ¬U x

/-- The least degree at which a nonzero polynomial vanishes on one color. -/
def witness (U : Finset α → Prop) (d : ℕ) : Prop :=
  ∃ c : Finset α → F, Bound d c ∧ (∃ x, c x ≠ 0) ∧
    ((∀ x, U x → eval c x = 0) ∨ ∀ x, ¬U x → eval c x = 0)

theorem exists_witness (U : Finset α → Prop) : ∃ d, witness U d := by
  let c := fun s : Finset α => if s = univ then (1 : F) else 0
  have van : ∀ x : Finset α, x ≠ univ → eval c x = 0 := by
    intro x hx
    apply sum_eq_zero
    intro s hs
    have n : s ≠ univ := fun he => hx (univ_subset_iff.mp (he ▸ mem_powerset.mp hs))
    simp [c,n]
  refine ⟨Fintype.card α,c,fun s hs => ((not_lt_of_ge (card_le_univ s)) hs).elim,
    ⟨univ, by simp [c]⟩,?_⟩
  by_cases h : U univ
  · exact .inr (fun x hx => van x (fun e => hx (e.symm ▸ h)))
  · exact .inl (fun x hx => van x (fun e => h (e ▸ hx)))

def AI (U : Finset α → Prop) := Nat.find (exists_witness U)

theorem ai_gt (U : Finset α → Prop) :
    d < AI U ↔ Full d U ∧ Full d (opp U) := by
  constructor
  · intro h
    have no (hw : witness U d) := (not_le_of_gt h) (Nat.find_min' (exists_witness U) hw)
    constructor
    · intro c hc hz x
      by_contra ne
      exact no ⟨c,hc,⟨x,ne⟩,.inl hz⟩
    · intro c hc hz x
      by_contra ne
      exact no ⟨c,hc,⟨x,ne⟩,.inr hz⟩
  · intro full
    by_contra! le
    obtain ⟨c,hc,⟨x,ne⟩,hv⟩ : witness U (AI U) := Nat.find_spec (exists_witness U)
    have bd : Bound d c := fun y hy => hc y (lt_of_le_of_lt le hy)
    exact ne (hv.elim (fun h => full.1 c bd h x) (fun h => full.2 c bd h x))

omit [Fintype α] in
/-- An upper bound of zero on the opposite nullity means an actual zero space. -/
theorem full_dimension (U : Finset α → Prop) (h : Full d U) : nullity d U = 0 := by
  let f : Empty → Finset α := Empty.elim
  rw [free_dimension U f (fun i => i.elim)]
  · simp
  intro c
  constructor
  · intro hc x ne
    obtain ⟨hb,hz⟩ := mem_space.mp hc
    exact (ne (h c hb hz x)).elim
  · intro he
    have z : c = 0 := funext (fun x => by
      by_contra hn
      obtain ⟨i,_⟩ := he x hn
      exact i.elim)
    rw [z]
    exact Submodule.zero_mem _

/-- Involution on coefficients restricted to the two kernel spaces. -/
theorem flip_nullity (U : Finset α → Prop) :
    nullity d U = nullity d (fun x => U xᶜ) := by
  let V := fun x : Finset α => U xᶜ
  have into {c : Finset α → F} (hc : c ∈ space d U) : flipCoeff c ∈ space d V :=
    mem_space.mpr ⟨flip_bound (mem_space.mp hc).1,fun x hx =>
      (eval_flip c x).trans ((mem_space.mp hc).2 xᶜ hx)⟩
  let e : space d U ≃ₗ[F] space d V :=
    { toFun := fun c => ⟨flipCoeff c.val, into c.property⟩
      invFun := fun c => ⟨flipCoeff c.val, mem_space.mpr
        ⟨flip_bound (mem_space.mp c.property).1,fun x hx => by
          rw [eval_flip]
          exact (mem_space.mp c.property).2 xᶜ (by simpa [V] using hx)⟩⟩
      left_inv := fun c => Subtype.ext (flip_involutive c.val)
      right_inv := fun c => Subtype.ext (flip_involutive c.val)
      map_add' := fun c e => Subtype.ext (flip_add c.val e.val)
      map_smul' := by
        intro a c
        apply Subtype.ext
        change flipCoeff (a • c.val) = a • flipCoeff c.val
        funext s
        simp only [flipCoeff, Pi.smul_apply, smul_eq_mul, mul_sum]
        apply sum_congr rfl
        intro t _
        split <;> simp }
  exact e.finrank_eq

abbrev PairHits (d : ℕ) (t : α) (a b : Finset α → Bool) :=
  {s : Finset α // s.card = d ∧ t ∉ s ∧ a s = true ∧ b s = true}

theorem paired_dimensions (t : α) (a b : Finset α → Bool)
    (hn : 2*d+2 ≤ Fintype.card α) :
    nullity d (paired d t a b) = Fintype.card (PairHits d t a b) ∧
    nullity d (opp (paired d t a b)) = 0 := by
  refine ⟨free_dimension _ (fun i : PairHits d t a b => i.val)
    (fun _ _ e => Subtype.ext e) ?_, full_dimension _ (paired_opposite_full t a b hn)⟩
  intro c
  rw [mem_space]
  constructor
  · rintro ⟨hc,hz⟩ s ne
    exact ⟨⟨s,(paired_kernel d t a b c hc).mp hz s ne⟩,rfl⟩
  · intro h
    have desc (s) (ne : c s ≠ 0) : s.card = d ∧ t ∉ s ∧ a s = true ∧ b s = true := by
      obtain ⟨i,rfl⟩ := h s ne
      exact i.property
    have hc : Bound d c := by
      intro s lt
      by_contra he
      exact (ne_of_gt lt) (desc s he).1
    exact ⟨hc,(paired_kernel d t a b c hc).mpr desc⟩

theorem paired_exact (t : α) (a b : Finset α → Bool)
    (hn : 2*d+2 ≤ Fintype.card α) (hit : Nonempty (PairHits d t a b)) :
    AI (paired d t a b) = d := by
  apply le_antisymm
  · by_contra! high
    have eq := full_dimension _ ((ai_gt _).mp high).1
    have pos := Fintype.card_pos_iff.mpr hit
    exact (ne_of_gt pos) ((paired_dimensions t a b hn).1.symm.trans eq)
  · by_contra! low
    have small (e) (he : e < d) : Full e (paired d t a b) := by
      intro c hc hz s
      by_contra ne
      have bd : Bound d c := fun z h => hc z (lt_trans he h)
      have hs := ((paired_kernel d t a b c bd).mp hz s ne).1
      exact ne (hc s (hs.symm ▸ he))
    have upper : Full (AI (paired d t a b)) (opp (paired d t a b)) := by
      intro c hc hz
      exact paired_opposite_full t a b hn c (fun s lt => hc s (lt_trans low lt)) hz
    exact (lt_irrefl _) ((ai_gt _).mpr ⟨small _ low,upper⟩)

abbrev Hits (a b : ι → Bool) := {i : ι // a i = true ∧ b i = true}

namespace Slots
variable (g : Slots α ι d) (a b : ι → Bool)

omit [Fintype α] in
theorem chosen_dimension [Fintype ι] :
    nullity d (g.selected a b) = Fintype.card (Hits a b) := by
  apply free_dimension _ (fun i : Hits a b => g.q i.val)
  · intro i j e
    apply Subtype.ext
    apply (g.qw i.val j.val).mp
    rw [show g.q i.val = g.q j.val from e]
    exact (g.qw j.val j.val).mpr rfl
  intro c
  rw [mem_space]
  constructor
  · rintro ⟨hc,hz⟩ s ne
    obtain ⟨i,eq,hi⟩ := (g.kernel a b c hc).mp hz s ne
    exact ⟨⟨i,hi⟩,eq⟩
  · intro h
    have hc : Bound d c := by
      intro s lt
      by_contra he
      obtain ⟨i,rfl⟩ := h s he
      rw [g.cq] at lt
      exact (lt_irrefl _) lt
    refine ⟨hc,(g.kernel a b c hc).mpr ?_⟩
    intro s ne
    obtain ⟨i,eq⟩ := h s ne
    exact ⟨i.val,eq,i.property⟩

variable (hn : Fintype.card α = 2*d+1)
    (hv : ∀ i, (g.v i).card = d+1) (hw : ∀ i, (g.w i).card = d+1)

include hn hv hw in
theorem dimensions [Fintype ι] :
    nullity d (g.selected a b) = Fintype.card (Hits a b) ∧
    nullity d (opp (g.selected a b)) = Fintype.card (Hits a b) := by
  refine ⟨g.chosen_dimension a b,?_⟩
  have pred : opp (g.selected a b) = fun x => (g.opposite hn hv hw).selected b a xᶜ :=
    funext (fun x => propext (g.opposite_selected a b hn hv hw x))
  rw [pred, ← flip_nullity, chosen_dimension]
  exact Fintype.card_congr
    ⟨fun i => ⟨i.val,i.property.symm⟩,fun i => ⟨i.val,i.property.symm⟩,
      fun _ => rfl,fun _ => rfl⟩

omit [Fintype α] in
theorem lower_full {e : ℕ} (he : e < d) : Full e (g.selected a b) := by
  intro c hc hz s
  by_contra ne
  have bd : Bound d c := fun z h => hc z (lt_trans he h)
  obtain ⟨i,rfl,_⟩ := (g.kernel a b c bd).mp hz s ne
  exact ne (hc _ (by rw [g.cq]; exact he))

include hn hv hw in
theorem exact_immunity (hit : Nonempty (Hits a b)) : AI (g.selected a b) = d := by
  apply le_antisymm
  · by_contra! high
    obtain ⟨i⟩ := hit
    exact (g.full_iff a b).mp ((ai_gt _).mp high).1 i.val i.property
  · by_contra! low
    have pred : opp (g.selected a b) = fun x => (g.opposite hn hv hw).selected b a xᶜ :=
      funext (fun x => propext (g.opposite_selected a b hn hv hw x))
    apply lt_irrefl (AI (g.selected a b))
    apply (ai_gt _).mpr
    refine ⟨g.lower_full a b low,?_⟩
    rw [pred,flip_full]
    exact (g.opposite hn hv hw).lower_full b a low
end Slots
end LocalRank

namespace LocalRank.Slots
open Finset
open scoped Classical
variable {α ι : Type} [DecidableEq α] [Fintype α] [Fintype ι] {d : ℕ}

/-- Count the exchanges, including arbitrary choices on colliding slots. -/
theorem balanced (g : Slots α ι d) (a b : ι → Bool)
    (hn : Fintype.card α = 2*d+1)
    (hv : ∀ i, (g.v i).card = d+1) (hw : ∀ i, (g.w i).card = d+1) :
    2 * Fintype.card {x : Finset α // g.selected a b x} = 2 ^ Fintype.card α := by
  let D := univ.filter (fun x : Finset α => x.card ≤ d)
  let U := univ.filter (fun x : Finset α => g.selected a b x)
  let lo := fun i => if a i then g.q i else g.p i
  let hi := fun i => if b i then g.v i else g.w i
  have ml (i j) : lo i ⊆ g.w j ↔ i = j := by
    dsimp only [lo]
    split <;> simp [g.qw,g.pw]
  have mh (i j) : g.p i ⊆ hi j ↔ i = j := by
    dsimp only [hi]
    split <;> simp [g.pv,g.pw]
  have il : Function.Injective lo := by
    intro i j h
    apply (ml i j).mp
    rw [h]
    exact (ml j j).mpr rfl
  have ih : Function.Injective hi := by
    intro i j h
    apply (mh i j).mp
    rw [← h]
    exact (mh i i).mpr rfl
  have deleted : D \ U = univ.image lo := by
    ext x
    simp only [D,U,mem_sdiff,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨hx,no⟩
      obtain ⟨i,e⟩ := (g.outside_low a b hv hw x hx).mp no
      exact ⟨i,e.symm⟩
    · rintro ⟨i,rfl⟩
      have h : (lo i).card ≤ d := by dsimp [lo]; split <;> simp [g.cq,g.cp]
      exact ⟨h,(g.outside_low a b hv hw _ h).mpr ⟨i,rfl⟩⟩
  have added : U \ D = univ.image hi := by
    ext x
    simp only [D,U,mem_sdiff,mem_filter,mem_univ,true_and,mem_image,not_le]
    constructor
    · rintro ⟨yes,hx⟩
      obtain ⟨i,e⟩ := (g.selected_high a b _ hx).mp yes
      exact ⟨i,e.symm⟩
    · rintro ⟨i,rfl⟩
      have h : d < (hi i).card := by dsimp [hi]; split <;> simp [hv,hw]
      exact ⟨(g.selected_high a b _ h).mpr ⟨i,rfl⟩,h⟩
  have same : D.card = U.card := by
    have r := card_sdiff_add_card_inter D U
    have s := card_sdiff_add_card_inter U D
    rw [deleted, card_image_of_injective _ il] at r
    rw [added, card_image_of_injective _ ih, inter_comm] at s
    exact r.symm.trans s
  have half : D.card = Dᶜ.card := by
    refine card_bij' (fun x _ => xᶜ) (fun x _ => xᶜ) ?_ ?_ ?_ ?_
    · intro x hx
      simp [D,hn,card_compl] at hx ⊢
      all_goals omega
    · intro x hx
      simp [D,hn,card_compl] at hx ⊢
      all_goals omega
    · exact fun x _ => compl_compl x
    · exact fun x _ => compl_compl x
  have total := card_add_card_compl D
  rw [← half, Fintype.card_finset] at total
  rw [Fintype.card_subtype, two_mul]
  change U.card + U.card = _
  rw [← same,total]
end LocalRank.Slots
