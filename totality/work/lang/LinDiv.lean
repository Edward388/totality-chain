/-
  lang/LinDiv — a divisor of x − β has degree at most one (TowerExists step T4, primitive element). Over a field
  (lang/ResEuclid.FieldT, 1 ≠ 0):
    nz_of_false   isZ a = false ⇒ a ≠ 0
    mul_nz        isZ c = isZ e = false ⇒ c e ≠ 0
    top_trim      a nonempty trimmed list (found/Mot57.trim) has a top coefficient c, isZ c = false, at its last index
    top_lin       x − β = [−β, 1] has top coefficient 1 at index 1
    deg_sum       D t ≡ x − β with nonzero tops at n, k  ⇒  n + k = 1
    lin_div       D, t trimmed and nonempty, D t ≡ x − β  ⇒  |D| ≤ 2   (D = e0 + e1 x)
  Lean 4 core plus lang/PolyTop and lang/ResEuclid; proofs by hand (lib_ring), no axioms.
-/
import lang.PolyTop
import lang.ResEuclid

namespace LinDiv

open DetChain (CRing mul_zero)
open Found.Mot57 (coef Ext trim cz)
open Found.Mot58 (mulR)
open ResEuclid (FieldT)
open PolyTop (TopAt top_mul top_ext top_unique)

variable {R : Type} (K : CRing R) (F : FieldT K)

/-- a coefficient with isZ false is nonzero (given 1 ≠ 0). -/
theorem nz_of_false (h10 : K.one = K.zero → False) (a : R) (h : F.Z.isZ a = false) : a = K.zero → False :=
  fun ha => h10 ((F.inv_mul a h).symm.trans (by rw [ha]; exact mul_zero K _))

/-- a product of coefficients with isZ false is nonzero. -/
theorem mul_nz (h10 : K.one = K.zero → False) (c e : R) (hc : F.Z.isZ c = false) (he : F.Z.isZ e = false) :
    K.mul c e = K.zero → False := fun h => h10 (by
  calc K.one = K.mul (K.mul (F.inv e) e) (K.mul (F.inv c) c) := by rw [F.inv_mul c hc, F.inv_mul e he]; lib_ring
    _ = K.mul (K.mul (F.inv e) (F.inv c)) (K.mul c e) := by lib_ring
    _ = K.zero := by rw [h]; exact mul_zero K _)

/-- **a nonempty trimmed list has a nonzero top at its last index**. -/
theorem top_trim : ∀ l : List R, trim F.Z.isZ l = l → (l = [] → False) →
    Exists fun n => Exists fun c => l.length = n + 1 ∧ TopAt K l n c ∧ F.Z.isZ c = false
  | [], _, hne => (hne rfl).elim
  | a :: l, htr, _ =>
    match hl : trim F.Z.isZ l with
    | [] => by
      have h1 : cz F.Z.isZ a (trim F.Z.isZ l) = a :: l := htr
      rw [hl] at h1
      cases hz : F.Z.isZ a with
      | true =>
        have h2 : ([] : List R) = a :: l := by
          have e : cz F.Z.isZ a [] = (match F.Z.isZ a with | true => [] | false => [a]) := rfl
          rw [e, hz] at h1; exact h1
        exact nomatch h2
      | false =>
        have h2 : [a] = a :: l := by
          have e : cz F.Z.isZ a [] = (match F.Z.isZ a with | true => [] | false => [a]) := rfl
          rw [e, hz] at h1; exact h1
        have hl0 : l = [] := (List.cons.inj h2).2.symm
        subst hl0
        exact ⟨0, a, rfl, And.intro rfl (fun _ => rfl), hz⟩
    | b :: t => by
      have h1 : cz F.Z.isZ a (trim F.Z.isZ l) = a :: l := htr
      rw [hl] at h1
      have h2 : a :: b :: t = a :: l := h1
      have hl' : trim F.Z.isZ l = l := hl.trans (List.cons.inj h2).2
      have hne : l = [] → False := fun e => nomatch ((e.symm.trans hl'.symm).trans hl)
      match top_trim l hl' hne with
      | ⟨n, c, hlen, ⟨ht1, ht2⟩, hc⟩ =>
        exact ⟨n + 1, c, congrArg Nat.succ hlen, And.intro ht1 (fun m => ht2 m), hc⟩

/-- x − β has top coefficient 1 at index 1. -/
theorem top_lin (β : R) : TopAt K [K.neg β, K.one] 1 K.one := And.intro rfl (fun _ => rfl)

/-- **degrees add up to one**. -/
theorem deg_sum (D t : List R) (β : R) (hE : Ext K (mulR K D t) [K.neg β, K.one]) (n k : Nat) (c e : R)
    (hD : TopAt K D n c) (ht : TopAt K t k e) (hce : K.mul c e = K.zero → False) (h10 : K.one = K.zero → False) :
    n + k = 1 :=
  top_unique K [K.neg β, K.one] (n + k) 1 (K.mul c e) K.one
    (top_ext K _ _ hE (n + k) (K.mul c e) (top_mul K t k e ht D n c hD)) (top_lin K β) hce h10

/-- **a divisor of x − β has at most two coefficients**. -/
theorem lin_div (h10 : K.one = K.zero → False) (D t : List R) (β : R)
    (hD : trim F.Z.isZ D = D) (hDn : D = [] → False) (ht : trim F.Z.isZ t = t) (htn : t = [] → False)
    (hE : Ext K (mulR K D t) [K.neg β, K.one]) : D.length ≤ 2 :=
  match top_trim K F D hD hDn, top_trim K F t ht htn with
  | ⟨n, c, hlD, tD, hc⟩, ⟨k, e, _, tt, he⟩ =>
    have hs : n + k = 1 := deg_sum K D t β hE n k c e tD tt (mul_nz K F h10 c e hc he) h10
    have hn : n ≤ 1 := hs ▸ Nat.le_add_right n k
    hlD ▸ Nat.succ_le_succ hn

end LinDiv

#print axioms LinDiv.nz_of_false
#print axioms LinDiv.mul_nz
#print axioms LinDiv.top_trim
#print axioms LinDiv.top_lin
#print axioms LinDiv.deg_sum
#print axioms LinDiv.lin_div
