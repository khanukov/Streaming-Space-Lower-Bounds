import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Algebra over the Boolean cube. A point is the finite set of its 1-coordinates.
An ANF is stored by coefficients, zero off its allowed degrees. -/
namespace LocalRank
abbrev F := ZMod 2
variable {α ι : Type} [DecidableEq α]

def eval (c : Finset α → F) (x : Finset α) : F := ∑ s ∈ x.powerset, c s

def Bound (d : ℕ) (c : Finset α → F) : Prop := ∀ s, d < s.card → c s = 0

def Full (d : ℕ) (S : Finset α → Prop) : Prop :=
  ∀ c, Bound d c → (∀ x, S x → eval c x = 0) → ∀ x, c x = 0

omit [DecidableEq α] in
theorem small_zero {d : ℕ} {c : Finset α → F}
    (h : ∀ x : Finset α, x.card < d → eval c x = 0) (x : Finset α)
    (hx : x.card < d) : c x = 0 := by
  induction x using Finset.strongInductionOn with
  | _ x ih =>
    have e := h x hx
    unfold eval at e
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_powerset.mpr (Finset.Subset.refl _))] at e
    · exact e
    · intro y hy hne
      have hs := Finset.mem_powerset.mp hy
      exact ih y ⟨hs, fun z => hne (Finset.Subset.antisymm hs z)⟩
        (lt_of_le_of_lt (Finset.card_le_card hs) hx)

omit [DecidableEq α] in
/-- Only degree d coefficients can remain after the low ball is sampled. -/
theorem on_layer {d : ℕ} {c : Finset α → F}
    (h : ∀ x : Finset α, x.card < d → eval c x = 0) (x : Finset α)
    (hx : x.card = d) : eval c x = c x := by
  unfold eval
  apply Finset.sum_eq_single_of_mem x (Finset.mem_powerset.mpr (Finset.Subset.refl _))
  intro y hy hne
  apply small_zero h
  have hs := Finset.mem_powerset.mp hy
  exact lt_of_not_ge (fun hge => hne (Finset.eq_of_subset_of_card_le hs (hx ▸ hge : x.card ≤ y.card)))

/-- Incidence conditions on the four reserved points of each coordinate.
No cardinality or rank hypothesis is hidden in this structure. -/
structure Slots (α ι : Type) [DecidableEq α] (d : ℕ) where
  p : ι → Finset α
  q : ι → Finset α
  v : ι → Finset α
  w : ι → Finset α
  cp : ∀ i, (p i).card = d
  cq : ∀ i, (q i).card = d
  pv : ∀ i j, p i ⊆ v j ↔ i = j
  qv : ∀ i j, ¬ q i ⊆ v j
  pw : ∀ i j, p i ⊆ w j ↔ i = j
  qw : ∀ i j, q i ⊆ w j ↔ i = j

namespace Slots
variable {d : ℕ} (g : Slots α ι d) (a b : ι → Bool)

def fixed (x : Finset α) : Prop :=
  x.card < d ∨ (x.card = d ∧ ∀ i, x ≠ g.p i ∧ x ≠ g.q i)

def selected (x : Finset α) : Prop :=
  g.fixed x ∨ (∃ i, x = if a i then g.p i else g.q i) ∨
  (∃ i, x = if b i then g.v i else g.w i)

theorem residual {c : Finset α → F} (hc : Bound d c)
    (h : ∀ x, g.fixed x → eval c x = 0) (x) (ne : c x ≠ 0) :
    ∃ i, x = g.p i ∨ x = g.q i := by
  have low : ∀ s : Finset α, s.card < d → eval c s = 0 := fun s hs => h s (.inl hs)
  have he : x.card = d := le_antisymm (le_of_not_gt (fun ht => ne (hc x ht)))
    (le_of_not_gt (fun ht => ne (small_zero low x ht)))
  by_contra hno
  apply ne
  rw [← on_layer low x he]
  exact h x (.inr ⟨he, fun i => ⟨fun e => hno ⟨i,.inl e⟩,fun e => hno ⟨i,.inr e⟩⟩⟩)

theorem high_rows {c : Finset α → F} (hc : Bound d c)
    (h : ∀ x, g.fixed x → eval c x = 0) (i : ι) :
    eval c (g.v i) = c (g.p i) ∧ eval c (g.w i) = c (g.p i) + c (g.q i) := by
  have hv := (g.pv i i).mpr rfl
  have hp := (g.pw i i).mpr rfl
  have hq := (g.qw i i).mpr rfl
  have hpq : g.p i ≠ g.q i := fun e => g.qv i i (e ▸ hv)
  unfold eval
  constructor
  · apply Finset.sum_eq_single_of_mem _ (Finset.mem_powerset.mpr hv)
    intro s hs he
    by_contra hn
    obtain ⟨j, rfl | rfl⟩ := g.residual hc h s hn
    · exact he (congrArg g.p ((g.pv j i).mp (Finset.mem_powerset.mp hs)))
    · exact g.qv j i (Finset.mem_powerset.mp hs)
  · have hsub : ({g.p i, g.q i} : Finset (Finset α)) ⊆ (g.w i).powerset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_powerset.mpr hp
      · exact Finset.mem_powerset.mpr hq
    rw [← Finset.sum_subset hsub, Finset.sum_pair hpq]
    intro s hs he
    by_contra hn
    apply he
    simp only [Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨j, rfl | rfl⟩ := g.residual hc h s hn
    · exact .inl (congrArg g.p ((g.pw j i).mp (Finset.mem_powerset.mp hs)))
    · exact .inr (congrArg g.q ((g.qw j i).mp (Finset.mem_powerset.mp hs)))

theorem slot_system (a b : Bool) (p q : F) :
    ((if a then p else q) = 0 ∧ (if b then p else p + q) = 0) ↔
    (p = 0 ∧ (a = true ∧ b = true ∨ q = 0)) := by
  cases a <;> cases b <;> by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp [hp,hq]

/-- Complete kernel description for the selected color. -/
theorem kernel (c : Finset α → F) (hc : Bound d c) :
    (∀ x, g.selected a b x → eval c x = 0) ↔
    (∀ x, c x ≠ 0 → ∃ i, x = g.q i ∧ a i = true ∧ b i = true) := by
  constructor
  · intro h
    have hf : ∀ x, g.fixed x → eval c x = 0 := fun x hx => h x (.inl hx)
    have hl : ∀ s : Finset α, s.card < d → eval c s = 0 := fun s hs => hf s (.inl hs)
    intro s hn
    obtain ⟨i,hi⟩ := g.residual hc hf s hn
    obtain ⟨hv, hw⟩ := g.high_rows hc hf i
    have ha := h _ (.inr (.inl ⟨i,rfl⟩))
    have hb := h _ (.inr (.inr ⟨i,rfl⟩))
    rw [apply_ite (eval c), on_layer hl _ (g.cp i), on_layer hl _ (g.cq i)] at ha
    rw [apply_ite (eval c), hv, hw] at hb
    obtain ⟨hp,hq⟩ := (slot_system (a i) (b i) _ _).mp ⟨ha,hb⟩
    rcases hi with rfl | rfl
    · exact (hn hp).elim
    · exact ⟨i, rfl, hq.resolve_right hn⟩
  · intro h x hx
    apply Finset.sum_eq_zero
    intro s hs
    by_contra hn
    obtain ⟨i,rfl,ha,hb⟩ := h s hn
    have sub := Finset.mem_powerset.mp hs
    have hle := Finset.card_le_card sub
    rw [g.cq] at hle
    rcases hx with (hlt | ⟨he, ho⟩) | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (not_lt_of_ge hle) hlt
    · exact (ho i).2 (Finset.eq_of_subset_of_card_le sub (by rw [he, g.cq])).symm
    · split at sub
      · exact g.qv i j (sub.trans ((g.pv j j).mpr rfl))
      · have hij := (g.qw i j).mp (sub.trans ((g.qw j j).mpr rfl))
        subst j
        contradiction
    · split at sub
      · exact g.qv i j sub
      · have hij := (g.qw i j).mp sub
        subst j
        contradiction

theorem full_iff : Full d (g.selected a b) ↔ ∀ i, ¬(a i = true ∧ b i = true) := by
  constructor
  · intro h i hi
    let c : Finset α → F := fun x => if x = g.q i then 1 else 0
    have hc : Bound d c := by
      intro s hs
      have hn : s ≠ g.q i := fun e => (ne_of_gt hs) ((congrArg Finset.card e).trans (g.cq i))
      simp [c,hn]
    have hz : ∀ x, g.selected a b x → eval c x = 0 := by
      apply (g.kernel a b c hc).mpr
      intro x hx
      refine ⟨i, ?_, hi⟩
      apply Classical.byContradiction
      intro e
      exact hx (by simp [c,e])
    have one := h c hc hz (g.q i)
    simp [c] at one
  · intro h c hc hz s
    apply Classical.byContradiction
    intro hn
    obtain ⟨i, _, hi⟩ := (g.kernel a b c hc).mp hz s hn
    exact h i hi
end Slots
end LocalRank

namespace LocalRank
variable {α : Type} [DecidableEq α]

/-- T indexes the ordinary coordinates of the point, with three distinguished
coordinates reserved for the four choices. -/
def Index (a b c : α) (k : ℕ) :=
  {T : Finset α // T.card = k ∧ a ∉ T ∧ b ∉ T ∧ c ∉ T}

def concrete (a b c : α) (hab : a ≠ b) (_hac : a ≠ c) (hbc : b ≠ c)
    (k : ℕ) : Slots α (Index a b c k) (k+1) := by
  let T : Index a b c k → Finset α := fun i => i.val
  have clear (i : Index a b c k) :
      (T i).card = k ∧ a ∉ T i ∧ b ∉ T i ∧ c ∉ T i := i.property
  have recover (i j : Index a b c k) (x y z : α)
      (hy : y ∉ T i) (hz : z ∉ T i)
      (h : insert x (T i) ⊆ insert y (insert z (T j))) : i = j := by
    have hs : T i ⊆ T j := by
      intro u hu
      have hu' := h (Finset.mem_insert_of_mem hu)
      rw [Finset.mem_insert, Finset.mem_insert] at hu'
      rcases hu' with rfl | rfl | hu'
      · contradiction
      · contradiction
      · exact hu'
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [(clear i).1,(clear j).1]))
  refine ⟨fun i => insert a (T i), fun i => insert b (T i),
    fun i => insert a (insert c (T i)), fun i => insert a (insert b (T i)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Finset.card_insert_of_not_mem (clear i).2.1, (clear i).1]
  · intro i
    rw [Finset.card_insert_of_not_mem (clear i).2.2.1, (clear i).1]
  · intro i j
    refine ⟨recover i j a a c (clear i).2.1 (clear i).2.2.2, ?_⟩
    rintro rfl u hu
    simp only [Finset.mem_insert] at *
    exact hu.imp_right Or.inr
  · intro i j h
    have hit := h (Finset.mem_insert_self b (T i))
    simp [Ne.symm hab, hbc, (clear j).2.2.1] at hit
  · intro i j
    refine ⟨recover i j a a b (clear i).2.1 (clear i).2.2.1, ?_⟩
    rintro rfl u hu
    simp only [Finset.mem_insert] at *
    exact hu.imp_right Or.inr
  · intro i j
    refine ⟨recover i j b a b (clear i).2.1 (clear i).2.2.1, ?_⟩
    rintro rfl u hu
    exact Finset.mem_insert_of_mem hu

/-! The two-slot case. The reserved d-sets avoid the distinguished bit t.
All remaining sets of size at most d are sampled. -/
def paired (d : ℕ) (t : α) (a b : Finset α → Bool) (x : Finset α) : Prop :=
  x.card < d ∨ (x.card = d ∧ t ∈ x) ∨
  (∃ s : Finset α, s.card = d ∧ t ∉ s ∧
    ((a s = false ∧ x = s) ∨ (b s = false ∧ x = insert t s)))

theorem paired_kernel (d : ℕ) (t : α) (a b : Finset α → Bool)
    (c : Finset α → F) (hc : Bound d c) :
    (∀ x, paired d t a b x → eval c x = 0) ↔
    (∀ s, c s ≠ 0 → s.card = d ∧ t ∉ s ∧ a s = true ∧ b s = true) := by
  constructor
  · intro h
    have low : ∀ x : Finset α, x.card < d → eval c x = 0 := fun x hx => h x (.inl hx)
    have top (s : Finset α) (ne : c s ≠ 0) : s.card = d ∧ t ∉ s := by
      have hs : s.card = d := le_antisymm (le_of_not_gt (fun l => ne (hc s l)))
        (le_of_not_gt (fun l => ne (small_zero low s l)))
      exact ⟨hs, fun ht => ne ((on_layer low s hs).symm.trans (h s (.inr (.inl ⟨hs,ht⟩))))⟩
    intro s ne
    obtain ⟨hs,ht⟩ := top s ne
    refine ⟨hs,ht,?_,?_⟩
    · cases ha : a s
      · exact (ne ((on_layer low s hs).symm.trans
          (h s (.inr (.inr ⟨s,hs,ht,.inl ⟨ha,rfl⟩⟩))))).elim
      · rfl
    · cases hb : b s
      · have he := h (insert t s) (.inr (.inr ⟨s,hs,ht,.inr ⟨hb,rfl⟩⟩))
        unfold eval at he
        rw [Finset.sum_eq_single_of_mem s (Finset.mem_powerset.mpr (Finset.subset_insert _ _))] at he
        · exact (ne he).elim
        · intro u hu hne
          apply Classical.byContradiction
          intro hn
          obtain ⟨hc',ht'⟩ := top u hn
          have su : u ⊆ s := by
            intro y hy
            rcases Finset.mem_insert.mp ((Finset.mem_powerset.mp hu) hy) with rfl | hys
            · contradiction
            · exact hys
          exact hne (Finset.eq_of_subset_of_card_le su (by rw [hs,hc']))
      · rfl
  · intro h x hx
    apply Finset.sum_eq_zero
    intro s hs
    apply Classical.byContradiction
    intro hn
    obtain ⟨he,ht,ha,hb⟩ := h s hn
    have sub := Finset.mem_powerset.mp hs
    have le := Finset.card_le_card sub
    rw [he] at le
    rcases hx with hlt | ⟨hx,hx'⟩ | ⟨u,hu,_,(⟨hu',rfl⟩|⟨hu',rfl⟩)⟩
    · omega
    · exact ht ((Finset.eq_of_subset_of_card_le sub (by omega)).symm ▸ hx')
    · have e := Finset.eq_of_subset_of_card_le sub (by omega)
      rw [← e, ha] at hu'
      cases hu'
    · have su : s ⊆ u := by
        intro y hy
        rcases Finset.mem_insert.mp (sub hy) with rfl | hy'
        · contradiction
        · exact hy'
      have e := Finset.eq_of_subset_of_card_le su (by omega)
      rw [← e, hb] at hu'
      cases hu'
end LocalRank

namespace LocalRank.Mask
variable {X : Type}

/-- The second column is the *stop* predicate. A true bit suppresses the tail. -/
def run : List ((X → Bool) × (X → Bool)) → X → Bool
  | [], _ => false
  | (a,p) :: xs, x => (a x ^^ (!(p x) && run xs x))

def Legal (A B : (X → Bool) → Prop) (l : List ((X → Bool) × (X → Bool))) : Prop :=
  ∀ r ∈ l, A r.1 ∧ B r.2

/-- A and B may be any classes on the *restricted* domain. -/
theorem first_stop [Nonempty X] {A B : (X → Bool) → Prop}
    (a0 : A (fun _ => false)) (b1 : B (fun _ => true))
    (add : ∀ f g, A f → A g → A (fun x => f x ^^ g x))
    (l : List ((X → Bool) × (X → Bool))) (hl : Legal A B l) :
    ∃ p f, B p ∧ A f ∧ (∃ x, p x = true) ∧ ∀ x, p x = true → run l x = f x := by
  induction l with
  | nil =>
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨_, _, b1, a0, ⟨x,rfl⟩, fun _ _ => rfl⟩
  | cons head xs ih =>
    rcases head with ⟨a,p⟩
    obtain ⟨ha,hp⟩ := hl (a,p) (List.mem_cons_self ..)
    by_cases h : ∃ x, p x = true
    · exact ⟨p,a,hp,ha,h,fun x hx => by simp [run,hx]⟩
    · obtain ⟨q,f,hq,hf,hh,he⟩ := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
      refine ⟨q,_,hq,add a f ha hf,hh,?_⟩
      intro x hx
      have hz : p x = false := Bool.eq_false_iff.mpr (fun e => h ⟨x,e⟩)
      simp [run,hz,he x hx]

/-- On a nonempty subdomain there is a nonempty monochromatic product.
Taking degree classes for A and B yields the degree-sum bound. -/
theorem monochromatic [Nonempty X] {A B : (X → Bool) → Prop}
    (a0 : A (fun _ => false)) (a1 : A (fun _ => true)) (b1 : B (fun _ => true))
    (add : ∀ f g, A f → A g → A (fun x => f x ^^ g x))
    (l : List ((X → Bool) × (X → Bool))) (hl : Legal A B l) :
    ∃ p f v, B p ∧ A f ∧ (∃ x, (p x && f x) = true) ∧
      ∀ x, (p x && f x) = true → run l x = v := by
  obtain ⟨p,f,hp,hf,⟨x,hx⟩,he⟩ := first_stop a0 b1 add l hl
  cases h : f x with
  | false =>
    refine ⟨p,_,false,hp,add f _ hf a1,⟨x,by simp [hx,h]⟩,?_⟩
    intro y hy
    simp at hy
    rw [he y hy.1]
    exact hy.2
  | true =>
    refine ⟨p,f,true,hp,hf,⟨x,by simp [hx,h]⟩,?_⟩
    intro y hy
    simp at hy
    exact (he y hy.1).trans hy.2
end LocalRank.Mask

/-! A coloring is the subset of chunks assigned to Alice. The weights can be
squared acceptance gaps. This argument only assumes a per-coloring budget. -/
namespace LocalRank.Coloring
open Finset
variable {α ι : Type} [DecidableEq α]

/-- Any compatible prescription on at most k chunks keeps at least a
2^(-k) fraction of the colorings, stated after clearing denominators. -/
theorem coverage (s a b : Finset α) (k : ℕ)
    (hs : a ∪ b ⊆ s) (hd : Disjoint a b) (hk : (a ∪ b).card ≤ k) :
    s.powerset.card ≤ 2 ^ k * (s.powerset.filter
      (fun c => a ⊆ c ∧ Disjoint b c)).card := by
  have inj : (s \ (a ∪ b)).powerset.card ≤ (s.powerset.filter
      (fun c => a ⊆ c ∧ Disjoint b c)).card := by
    apply card_le_card_of_injOn (fun u => a ∪ u)
    · intro u hu
      have hu' := mem_powerset.mp hu
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, subset_union_left, ?_⟩
      · intro x hx
        rcases mem_union.mp hx with ha | h
        · exact hs (mem_union_left _ ha)
        · exact (mem_sdiff.mp (hu' h)).1
      · refine disjoint_left.mpr ?_
        intro x hb hx
        rcases mem_union.mp hx with ha | h
        · exact disjoint_left.mp hd ha hb
        · exact (mem_sdiff.mp (hu' h)).2 (mem_union_right _ hb)
    · have back : ∀ u ∈ (s \ (a ∪ b)).powerset, (a ∪ u) \ a = u := by
        intro u hu
        ext x
        have h : x ∈ u → x ∉ a := fun hx ha =>
          (mem_sdiff.mp (mem_powerset.mp hu hx)).2 (mem_union_left _ ha)
        simp only [mem_sdiff, mem_union]
        exact ⟨fun p => p.1.resolve_left p.2, fun hx => ⟨Or.inr hx, h hx⟩⟩
      intro u hu v hv he
      exact (back u hu).symm.trans ((congrArg (fun z => z \ a) he).trans (back v hv))
  rw [card_powerset] at inj ⊢
  calc
    2 ^ s.card = 2 ^ (a ∪ b).card * 2 ^ (s \ (a ∪ b)).card := by
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hs]
    _ ≤ _ := Nat.mul_le_mul (pow_le_pow_right₀ (by decide) hk) inj

/-- Average the budget over all chunk colorings. The weights do not
depend on the coloring, and retention events need not be independent. -/
theorem weighted_bound {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset α) (g : Finset ι) (a b : ι → Finset α) (k : ℕ) (w : ι → R) (cost : R)
    (good : ∀ i ∈ g, a i ∪ b i ⊆ s ∧ Disjoint (a i) (b i) ∧ (a i ∪ b i).card ≤ k)
    (hw : ∀ i ∈ g, 0 ≤ w i)
    (budget : ∀ c ∈ s.powerset,
      (∑ i ∈ g, if a i ⊆ c ∧ Disjoint (b i) c then w i else 0) ≤ cost) :
    (∑ i ∈ g, w i) ≤ (2 ^ k : ℕ) • cost := by
  have hpos : (0 : R) < (s.powerset.card : R) := by
    rw [Nat.cast_pos, card_powerset]
    exact pow_pos (by decide) _
  apply le_of_mul_le_mul_left _ hpos
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  let v := fun i c => if a i ⊆ c ∧ Disjoint (b i) c then w i else 0
  calc
    s.powerset.card • (∑ i ∈ g, w i) ≤
        ∑ i ∈ g, (2 ^ k : ℕ) • (∑ c ∈ s.powerset, v i c) := by
      rw [← sum_nsmul]
      apply sum_le_sum
      intro i hi
      obtain ⟨hs,hd,hk⟩ := good i hi
      dsimp only [v]
      rw [← sum_filter, sum_const, ← mul_smul]
      exact nsmul_le_nsmul_left (hw i hi) (coverage s (a i) (b i) k hs hd hk)
    _ = (2 ^ k : ℕ) • (∑ c ∈ s.powerset, ∑ i ∈ g, v i c) := by
      rw [sum_nsmul, sum_comm]
    _ ≤ (2 ^ k : ℕ) • (s.powerset.card • cost) :=
      nsmul_le_nsmul_right (sum_le_card_nsmul _ _ _ budget) _
    _ = _ := smul_comm _ _ _
end LocalRank.Coloring

/-! Complementation on the Boolean cube. Summing the coefficients above
a monomial gives its new coefficient after all variables are flipped. -/
namespace LocalRank
open Finset
variable {α ι : Type} [DecidableEq α] [Fintype α] {d : ℕ}

def flipCoeff (c : Finset α → F) (s : Finset α) : F :=
  ∑ t ∈ (univ : Finset α).powerset, if s ⊆ t then c t else 0

theorem flip_bound {c : Finset α → F} (hc : Bound d c) : Bound d (flipCoeff c) := by
  intro s hs
  apply sum_eq_zero
  intro t _
  split
  · exact hc t (lt_of_lt_of_le hs (card_le_card ‹s ⊆ t›))
  · rfl

theorem eval_flip (c : Finset α → F) (x : Finset α) :
    eval (flipCoeff c) x = eval c xᶜ := by
  have parts : (univ : Finset α).powerset.filter (fun t => t ⊆ xᶜ) = xᶜ.powerset := by
    ext t
    simp [mem_powerset]
  unfold eval flipCoeff
  rw [sum_comm, ← parts, sum_filter]
  refine sum_congr rfl ?_
  intro t _
  have sub : x.powerset.filter (fun s => s ⊆ t) = (x ∩ t).powerset := by
    ext s
    simp [mem_powerset, subset_inter_iff]
  have hempty : x ∩ t = ∅ ↔ t ⊆ xᶜ := by
    rw [← disjoint_iff_inter_eq_empty, disjoint_left]
    exact ⟨fun h a ha => mem_compl.mpr (fun hx => h hx ha),
      fun h a hx ha => mem_compl.mp (h ha) hx⟩
  rw [← sum_filter, sub, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  by_cases h : t ⊆ xᶜ
  · simp [hempty.mpr h, h]
  · have nz : (x ∩ t).card ≠ 0 := fun he => h (hempty.mp (card_eq_zero.mp he))
    have z : (2 : F) = 0 := by decide
    rw [if_neg h, z, zero_pow nz, zero_mul]

theorem flip_involutive (c : Finset α → F) : flipCoeff (flipCoeff c) = c := by
  have h : ∀ x : Finset α, x.card < Fintype.card α + 1 →
      eval (fun s => flipCoeff (flipCoeff c) s - c s) x = 0 := by
    intro x _
    unfold eval
    rw [sum_sub_distrib]
    change eval (flipCoeff (flipCoeff c)) x - eval c x = 0
    rw [eval_flip, eval_flip, compl_compl, sub_self]
  funext x
  exact sub_eq_zero.mp (small_zero h x (Nat.lt_succ_of_le (card_le_univ x)))

/-- The opposite color in the paired construction contains the complemented ball. -/
theorem paired_opposite_full (t : α) (a b : Finset α → Bool)
    (hn : 2*d + 2 ≤ Fintype.card α) : Full d (fun x => ¬ paired d t a b x) := by
  intro c hc h x
  have low : ∀ y : Finset α, y.card < d+1 → eval (flipCoeff c) y = 0 := by
    intro y hy
    rw [eval_flip]
    apply h
    have large : d+1 < yᶜ.card := by rw [card_compl]; omega
    rintro (hl | ⟨he, _⟩ | ⟨s,hs,_,(⟨_,he⟩|⟨_,he⟩)⟩)
    · omega
    · omega
    · rw [he, hs] at large
      omega
    · have he' := card_insert_le t s
      rw [he] at large
      omega
  have zero : ∀ y, flipCoeff c y = 0 := by
    intro y
    by_cases hs : d < y.card
    · exact flip_bound hc y hs
    · exact small_zero low y (by omega)
  rw [← flip_involutive c]
  rw [show flipCoeff c = fun _ => 0 from funext zero]
  simp [flipCoeff]

namespace Slots
variable (g : Slots α ι d) (a b : ι → Bool)
    (hn : Fintype.card α = 2*d+1)
    (hv : ∀ i, (g.v i).card = d+1) (hw : ∀ i, (g.w i).card = d+1)

include hn hv hw in
def opposite : Slots α ι d where
  p i := (g.w i)ᶜ
  q i := (g.v i)ᶜ
  v i := (g.q i)ᶜ
  w i := (g.p i)ᶜ
  cp i := by rw [card_compl, hw, hn]; omega
  cq i := by rw [card_compl, hv, hn]; omega
  pv i j := by rw [compl_subset_compl, g.qw, eq_comm]
  qv i j := by rw [compl_subset_compl]; exact g.qv j i
  pw i j := by rw [compl_subset_compl, g.pw, eq_comm]
  qw i j := by rw [compl_subset_compl, g.pv, eq_comm]


omit [Fintype α] in
include hv hw in
theorem outside_low (x : Finset α) (hx : x.card ≤ d) :
    (¬g.selected a b x) ↔ ∃ i, x = if a i then g.q i else g.p i := by
  have hp (i j) (e : g.p i = g.p j) : i = j := by
    apply (g.pv i j).mp
    rw [e]
    exact (g.pv j j).mpr rfl
  have hq (i j) (e : g.q i = g.q j) : i = j := by
    apply (g.qw i j).mp
    rw [e]
    exact (g.qw j j).mpr rfl
  have pq (i j) : g.p i ≠ g.q j := by
    intro e
    apply g.qv j i
    rw [← e]
    exact (g.pv i i).mpr rfl
  constructor
  · intro no
    have eq : x.card = d := le_antisymm hx (le_of_not_gt fun h => no (.inl (.inl h)))
    by_contra none
    apply no
    left
    right
    refine ⟨eq, fun i => ⟨?_,?_⟩⟩
    · intro e
      cases ha : a i
      · exact none ⟨i,by simp [ha,e]⟩
      · exact no (.inr (.inl ⟨i,by simp [ha,e]⟩))
    · intro e
      cases ha : a i
      · exact no (.inr (.inl ⟨i,by simp [ha,e]⟩))
      · exact none ⟨i,by simp [ha,e]⟩
  · rintro ⟨i,he⟩ (fix | ⟨j,hj⟩ | ⟨j,hj⟩)
    · have hcard : x.card = d := by rw [he]; split <;> simp [g.cp,g.cq]
      rcases fix with lt | ⟨_,other⟩
      · omega
      · split at he
        · exact (other i).2 he
        · exact (other i).1 he
    · have bad := he.symm.trans hj
      split at bad <;> split at bad
      · exact pq _ _ bad.symm
      · have ij := hq i j bad
        subst j
        contradiction
      · have ij := hp i j bad
        subst j
        contradiction
      · exact pq _ _ bad
    · rw [hj] at hx
      split at hx
      · rw [hv] at hx
        omega
      · rw [hw] at hx
        omega

omit [Fintype α] in
theorem selected_high (x : Finset α) (hx : d < x.card) :
    g.selected a b x ↔ ∃ i, x = if b i then g.v i else g.w i := by
  refine ⟨?_,fun h => .inr (.inr h)⟩
  rintro ((ht | ⟨he,_⟩) | ⟨i,he⟩ | high)
  · omega
  · omega
  · rw [he] at hx
    split at hx
    · rw [g.cp] at hx
      omega
    · rw [g.cq] at hx
      omega
  · exact high

/-- After complementation, the unselected rows have the same four-slot
structure with reversed row roles and the two input vectors exchanged. -/
theorem opposite_selected (x : Finset α) :
    (¬g.selected a b x) ↔ (g.opposite hn hv hw).selected b a xᶜ := by
  let k := g.opposite hn hv hw
  have kv : ∀ i, (k.v i).card = d+1 := by
    intro i
    change (g.q i)ᶜ.card = d+1
    rw [card_compl, g.cq, hn]
    omega
  have kw : ∀ i, (k.w i).card = d+1 := by
    intro i
    change (g.p i)ᶜ.card = d+1
    rw [card_compl, g.cp, hn]
    omega
  change (¬g.selected a b x) ↔ k.selected b a xᶜ
  by_cases hx : x.card ≤ d
  · have hc : d < xᶜ.card := by rw [card_compl,hn]; omega
    rw [g.outside_low a b hv hw x hx, k.selected_high b a _ hc]
    apply exists_congr
    intro i
    cases ha : a i <;> simp [k,opposite]
  · have hc : xᶜ.card ≤ d := by rw [card_compl,hn]; omega
    rw [← not_iff_not, not_not, k.outside_low b a kv kw _ hc,
      g.selected_high a b _ (lt_of_not_ge hx)]
    apply exists_congr
    intro i
    cases hb : b i <;> simp [k,opposite]

include hn hv hw in
/-- Complete coefficient description on the other color in the flipped basis. -/
theorem opposite_kernel (c : Finset α → F) (hc : Bound d c) :
    (∀ x, ¬g.selected a b x → eval c x = 0) ↔
    (∀ x, flipCoeff c x ≠ 0 → ∃ i, x = (g.v i)ᶜ ∧ b i = true ∧ a i = true) := by
  let k := g.opposite hn hv hw
  change _ ↔ (∀ x, flipCoeff c x ≠ 0 → ∃ i, x = k.q i ∧ b i = true ∧ a i = true)
  rw [← k.kernel b a (flipCoeff c) (flip_bound hc)]
  constructor
  · intro h y hy
    rw [eval_flip]
    apply h
    rw [g.opposite_selected a b hn hv hw, compl_compl]
    exact hy
  · intro h x hx
    have he := h xᶜ ((g.opposite_selected a b hn hv hw x).mp hx)
    rw [eval_flip, compl_compl] at he
    exact he
end Slots
end LocalRank

namespace LocalRank
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

/-- In the balanced construction the new free monomials are exactly the
complements of the V rows at intersection coordinates. -/
theorem concrete_opposite_kernel (u v w : α) (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (k : ℕ) (hn : Fintype.card α = 2*(k+1)+1)
    (a b : Index u v w k → Bool) (c : Finset α → F) (hc : Bound (k+1) c) :
    (∀ x, ¬(concrete u v w huv huw hvw k).selected a b x → eval c x = 0) ↔
    (∀ x, flipCoeff c x ≠ 0 →
      ∃ i : Index u v w k, x = (insert u (insert w i.val))ᶜ ∧ b i = true ∧ a i = true) := by
  let g := concrete u v w huv huw hvw k
  have hv : ∀ i, (g.v i).card = k+1+1 := by
    intro i
    obtain ⟨hk,h1,_,h3⟩ := i.property
    change (insert u (insert w i.val)).card = k+1+1
    rw [card_insert_of_not_mem (by simp [huw,h1]), card_insert_of_not_mem h3, hk]
  have hw : ∀ i, (g.w i).card = k+1+1 := by
    intro i
    obtain ⟨hk,h1,h2,_⟩ := i.property
    change (insert u (insert v i.val)).card = k+1+1
    rw [card_insert_of_not_mem (by simp [huv,h1]), card_insert_of_not_mem h2, hk]
  exact g.opposite_kernel a b hn hv hw c hc

end LocalRank

namespace LocalRank
open Finset
variable {α ι : Type} [DecidableEq α] [Fintype α] {d : ℕ}

/-- Additivity suffices for linearity over the two-element field. -/
theorem flip_add (c e : Finset α → F) :
    flipCoeff (c + e) = flipCoeff c + flipCoeff e := by
  funext s
  simp only [flipCoeff, Pi.add_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  split <;> simp

theorem flip_full (U : Finset α → Prop) :
    Full d (fun x => U xᶜ) ↔ Full d U := by
  have go (V W : Finset α → Prop) (ident : ∀ x, V x ↔ W xᶜ)
      (full : Full d V) : Full d W := by
    intro c hc h x
    have h' : ∀ y, V y → eval (flipCoeff c) y = 0 := by
      intro y hy
      rw [eval_flip]
      exact h _ ((ident y).mp hy)
    have hz : flipCoeff c = fun _ => 0 := funext (full _ (flip_bound hc) h')
    rw [← flip_involutive c,hz]
    simp [flipCoeff]
  exact ⟨go _ _ (fun _ => Iff.rfl),go _ _ (fun x => by simp)⟩

theorem Slots.both_full_iff (g : Slots α ι d) (a b : ι → Bool)
    (hn : Fintype.card α = 2*d+1)
    (hv : ∀ i, (g.v i).card = d+1) (hw : ∀ i, (g.w i).card = d+1) :
    (Full d (g.selected a b) ∧ Full d (fun x => ¬g.selected a b x)) ↔
        ∀ i, ¬(a i = true ∧ b i = true) := by
  have pred : (fun x => ¬g.selected a b x) =
      fun x => (g.opposite hn hv hw).selected b a xᶜ :=
    funext (fun x => propext (g.opposite_selected a b hn hv hw x))
  rw [pred, flip_full, g.full_iff, Slots.full_iff]
  exact ⟨And.left,fun h => ⟨h,fun i e => h i ⟨e.2,e.1⟩⟩⟩

end LocalRank
