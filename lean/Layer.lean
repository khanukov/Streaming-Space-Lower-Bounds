import LocalRank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod

/-! The full affine system on a single active layer. The test vector can
specify an arbitrary parity or a single row of the input matrix. -/
namespace LocalRank.Layer
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def unitVec (j : ι) (l : ι) : F := if l = j then 1 else 0

def dot (x y : ι → F) : F := ∑ i, x i * y i

@[simp] theorem basis_left (i : ι) (y : ι → F) : dot (unitVec i) y = y i := by
  simp [dot,unitVec,ite_mul]

@[simp] theorem basis_right (x : ι → F) (j : ι) : dot x (unitVec j) = x j := by
  simp [dot,unitVec,mul_ite]

omit [DecidableEq ι] in
@[simp] theorem zero_left (y : ι → F) : dot 0 y = 0 := by simp [dot]

def col (A : ι → ι → F) (j i : ι) := A i j

def linearRow (c s : F) (a b : ι → F) (flag : F) (x y : ι → F) :=
  c + flag*s + dot x a + dot y b

/-- Both anchors, data rows, all unaffected probes and the parity probe. -/
def Vanish (A : ι → ι → F) (u : ι → F) (j : ι) (c s : F) (a b : ι → F) :=
  linearRow c s a b 0 0 0 = 0 ∧ linearRow c s a b 1 0 0 = 0 ∧
  (∀ i, linearRow c s a b 0 (unitVec i) (A i) = 0) ∧
  (∀ l, l ≠ j → linearRow c s a b 1 0 (unitVec l) = 0) ∧
  linearRow c s a b 1 u 0 = 0

theorem twice (a : F) : a + a = 0 := by
  calc
    a + a = (1+1)*a := by ring
    _ = 0 := by rw [show (1+1 : F) = 0 by decide, zero_mul]

theorem kernel (A : ι → ι → F) (u : ι → F) (j : ι) (c s : F) (a b : ι → F) :
    Vanish A u j c s a b ↔ c = 0 ∧ s = 0 ∧
      (∀ l, b l = unitVec j l * b j) ∧
      (∀ i, a i = A i j * b j) ∧ dot u (col A j) * b j = 0 := by
  have form : Vanish A u j c s a b ↔ c = 0 ∧ s = 0 ∧
      (∀ i, a i + dot (A i) b = 0) ∧ (∀ l, l ≠ j → b l = 0) ∧ dot u a = 0 := by
    by_cases hc : c = 0
    · by_cases hs : s = 0 <;> simp [Vanish,linearRow,hc,hs]
    · simp [Vanish,linearRow,hc]
  have proj (hb : ∀ l, b l = unitVec j l * b j) (i) :
      dot (A i) b = A i j * b j := by
    unfold dot
    rw [sum_eq_single j]
    · intro l _ hl
      rw [hb l]
      simp [unitVec,hl]
    · simp
  have parity (ha : ∀ i, a i = A i j * b j) : dot u a = dot u (col A j) * b j := by
    unfold dot
    rw [sum_mul]
    exact sum_congr rfl (fun i _ => by rw [ha i, col, mul_assoc])
  rw [form]
  constructor
  · rintro ⟨hc,hs,data,probe,last⟩
    have hb (l) : b l = unitVec j l * b j := by
      by_cases eq : l = j
      · simp [unitVec,eq]
      · simp [unitVec,eq,probe l eq]
    have ha (i) : a i = A i j * b j := by
      have e := data i
      rw [proj hb i] at e
      exact add_right_cancel (e.trans (twice _).symm)
    exact ⟨hc,hs,hb,ha,(parity ha).symm.trans last⟩
  · rintro ⟨hc,hs,hb,ha,last⟩
    refine ⟨hc,hs,fun i => ?_,fun l ne => ?_,(parity ha).trans last⟩
    · rw [proj hb i,ha i,twice]
    · rw [hb l]
      simp [unitVec,ne]

theorem full_iff (A : ι → ι → F) (u : ι → F) (j : ι) :
    (∀ c s a b, Vanish A u j c s a b → c = 0 ∧ s = 0 ∧ a = 0 ∧ b = 0) ↔
    dot u (col A j) ≠ 0 := by
  constructor
  · intro h hz
    have v : Vanish A u j 0 0 (col A j) (unitVec j) := by
      rw [kernel]
      simp [hz,unitVec,col]
    have he := (h _ _ _ _ v).2.2.2
    have contra := congrFun he j
    simp [unitVec] at contra
  · intro ne c s a b v
    obtain ⟨hc,hs,hb,ha,hp⟩ := (kernel A u j c s a b).mp v
    have z := (mul_eq_zero.mp hp).resolve_left ne
    exact ⟨hc,hs,funext (fun i => by rw [ha i,z,mul_zero]; rfl),
      funext (fun i => by rw [hb i,z,mul_zero]; rfl)⟩

theorem index (A : ι → ι → F) (i j : ι) :
    (∀ c s a b, Vanish A (unitVec i) j c s a b → c = 0 ∧ s = 0 ∧ a = 0 ∧ b = 0) ↔
    A i j ≠ 0 := by rw [full_iff,basis_left,col]
end LocalRank.Layer
