import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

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
