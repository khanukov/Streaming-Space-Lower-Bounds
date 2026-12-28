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
