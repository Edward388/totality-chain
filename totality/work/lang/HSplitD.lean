/-
  lang/HSplitD — a polynomial has no more approximate roots than its length allows (LGL P2d-0, T4, K7c, MG9d-3a,
  toward AlgClos.Tower.galois). Splitting off x − t replaces the quotient Q by nextQ D t Q = (D Q) div (x − t),
  whose length drops by one (len_next). Starting from Q = H, after H.length pairwise distinct (up to D) approximate
  roots (up to m) the quotient is empty, so with k = 0 + 1 + … + (|T| − 1) (tri)
      D^k · H = m · E                                                                             (too_many)
  coefficientwise D^k H_i = m E_i (too_many_coef). For monic H of degree d this says that d + 1 approximate
  roots, pairwise distinct up to D, force D^k ≡ 0 mod m.
    len_map, len_addR, len_divLin, len_mk, len_mulR1, len_next, SplitL, splitL_nil, splitL_step, succ_add', tri, splitL_all, nil_of_len,
    too_many, coef_cmul, too_many_coef
  Lean 4 core plus lang/HSplitC and lang/PolQuot; proofs by hand (lib_ring), no axioms.
-/
import lang.HSplitC
import lang.PolQuot
import lib.RingTac

namespace HSplitD

open DetChain LibRing
open LibPoly (ev divLin)
open Found.Mot57 (coef Ext coef_trim)
open Found.Mot58 (mulR addR scal coef_add coef_scal mul_congr_l)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open HSplitB (evP lin cst lprod nextQ step_wit split_nil)
open HSplitC (AllPair AllRoot PairInv prod_inv pw_add)

theorem len_map {A B : Type} (f : A → B) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

theorem len_addR (n : Nat) : ∀ p q : List R, p.length ≤ n → q.length ≤ n → (addR K p q).length ≤ n
  | [], _, _, hq => hq
  | _ :: _, [], hp, _ => hp
  | _ :: p, _ :: q, hp, hq => by
    cases n with
    | zero => exact absurd hp (Nat.not_succ_le_zero _)
    | succ n => exact Nat.succ_le_succ (len_addR n p q (Nat.le_of_succ_le_succ hp) (Nat.le_of_succ_le_succ hq))

theorem len_divLin (a : R) : ∀ (p : List R) (n : Nat), p.length ≤ n + 1 → (divLin K a p).1.length ≤ n
  | [], n, _ => Nat.zero_le n
  | [_], n, _ => Nat.zero_le n
  | _ :: d :: p, n, h => by
    cases n with
    | zero => exact absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
    | succ n => exact Nat.succ_le_succ (len_divLin a (d :: p) n (Nat.le_of_succ_le_succ h))

theorem len_mk (l : List R) : (mk K Z l).1.length ≤ l.length := PolQuot.len_trim Z.isZ l

theorem len_mulR1 (q : List R) (n : Nat) (hq : q.length ≤ n + 1) :
    ∀ p : List R, p.length ≤ 1 → (mulR K p q).length ≤ n + 1
  | [], _ => Nat.zero_le _
  | [a], _ => len_addR K (n + 1) (scal K a q) [K.zero]
      (by show (q.map (K.mul a)).length ≤ n + 1; rw [len_map]; exact hq)
      (Nat.succ_le_succ (Nat.zero_le n))
  | _ :: _ :: p, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)

/-- **the next quotient is one shorter.** -/
theorem len_next (D t : R) (Q : PolT K Z) (n : Nat) (h : Q.1.length ≤ n + 1) : (nextQ K Z D t Q).1.length ≤ n :=
  Nat.le_trans (len_mk K Z _) (len_divLin K t _ n (Nat.le_trans (len_mk K Z _)
    (len_mulR1 K Q.1 n h (cst K Z D).1 (len_mk K Z [D]))))

/-- H splits along L with a quotient of length at most r. -/
def SplitL (m c : R) (H L : List R) (r : Nat) : Prop :=
  Exists fun Q : PolT K Z => Exists fun E : PolT K Z => Q.1.length ≤ r ∧
    (polRing K Z).mul (cst K Z c) (mk K Z H)
      = (polRing K Z).add ((polRing K Z).mul (lprod K Z L) Q) ((polRing K Z).mul (cst K Z m) E)

theorem splitL_nil (m : R) (H : List R) : SplitL K Z m K.one H [] H.length := by
  refine ⟨mk K Z H, (polRing K Z).zero, len_mk K Z H, ?_⟩
  show (polRing K Z).mul (polRing K Z).one (mk K Z H)
    = (polRing K Z).add ((polRing K Z).mul (polRing K Z).one (mk K Z H)) ((polRing K Z).mul (cst K Z m) (polRing K Z).zero)
  lib_ring

theorem splitL_step (m c D B F e t : R) (H L : List R) (r : Nat) (hs : SplitL K Z m c H L (r + 1))
    (hH : ev K H t = K.mul m e) (hB : K.mul B (evP K Z (lprod K Z L) t) = K.add D (K.mul m F)) :
    SplitL K Z m (K.mul c D) H (t :: L) r := by
  obtain ⟨Q, E, hl, hQ⟩ := hs
  obtain ⟨E', h⟩ := step_wit K Z m c D B F e t H L Q E hQ hH hB
  exact ⟨nextQ K Z D t Q, E', len_next K Z D t Q r hl, h⟩

theorem succ_add' (a : Nat) : ∀ b : Nat, (a + 1) + b = a + (b + 1)
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (succ_add' a b)

/-- the exponent 0 + 1 + … + (n − 1). -/
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n

/-- **splitting along a list with the length tracked**, multiplier D^(0 + 1 + … + (|T| − 1)). -/
theorem splitL_all (m D : R) (H : List R) : ∀ (T : List R) (r : Nat), AllPair K m D T → AllRoot K m H T →
    T.length + r = H.length → SplitL K Z m (pw K D (tri T.length)) H T r
  | [], r, _, _, hl => by
      have e : r = H.length := (Nat.zero_add r).symm.trans hl
      rw [e]
      exact splitL_nil K Z m H
  | t :: T, r, hp, hr, hl => by
    have hk := splitL_all m D H T (r + 1) hp.2 (fun s hs => hr s (List.Mem.tail t hs))
      ((succ_add' T.length r).symm.trans hl)
    obtain ⟨e, he⟩ := hr t (List.Mem.head T)
    obtain ⟨B, F, hB⟩ := prod_inv K Z m D t T hp.1
    have hs := splitL_step K Z m (pw K D (tri T.length)) (pw K D T.length) B F e t H T r hk he hB
    rw [← pw_add K D (tri T.length) T.length] at hs
    exact hs

theorem nil_of_len : ∀ Q : PolT K Z, Q.1.length ≤ 0 → Q = (polRing K Z).zero
  | ⟨[], _⟩, _ => rfl
  | ⟨_ :: _, _⟩, h => absurd h (Nat.not_succ_le_zero _)

/-- **too many approximate roots**: H.length pairwise distinct approximate roots give D^k H = m E. -/
theorem too_many (m D : R) (H T : List R) (hp : AllPair K m D T) (hr : AllRoot K m H T) (hl : T.length = H.length) :
    Exists fun E : PolT K Z =>
      (polRing K Z).mul (cst K Z (pw K D (tri T.length))) (mk K Z H) = (polRing K Z).mul (cst K Z m) E := by
  obtain ⟨Q, E, hQl, hQ⟩ := splitL_all K Z m D H T 0 hp hr hl
  refine ⟨E, ?_⟩
  rw [hQ, nil_of_len K Z Q hQl]
  lib_ring

theorem coef_cmul (c : R) (X : PolT K Z) (i : Nat) :
    coef K ((polRing K Z).mul (cst K Z c) X).1 i = K.mul c (coef K X.1 i) := by
  show coef K (mk K Z (mulR K (mk K Z [c]).1 X.1)).1 i = _
  rw [ext_mk K Z _ i, mul_congr_l K X.1 _ _ (ext_mk K Z [c]) i]
  show coef K (addR K (scal K c X.1) [K.zero]) i = _
  rw [coef_add, coef_scal]
  cases i with
  | zero => show K.add _ K.zero = _; lib_ring
  | succ i => show K.add _ K.zero = _; lib_ring

/-- **too many approximate roots, coefficientwise**: D^k H_i = m E_i. -/
theorem too_many_coef (Zt : ZTest K) (m D : R) (H T : List R) (hp : AllPair K m D T) (hr : AllRoot K m H T)
    (hl : T.length = H.length) :
    Exists fun E : List R => ∀ i, K.mul (pw K D (tri T.length)) (coef K H i) = K.mul m (coef K E i) := by
  obtain ⟨E, h⟩ := too_many K Zt m D H T hp hr hl
  refine ⟨E.1, fun i => ?_⟩
  have e := congrArg (fun X => coef K X.1 i) h
  have e' : coef K ((polRing K Zt).mul (cst K Zt (pw K D (tri T.length))) (mk K Zt H)).1 i
      = coef K ((polRing K Zt).mul (cst K Zt m) E).1 i := e
  rw [coef_cmul K Zt, coef_cmul K Zt, ext_mk K Zt H i] at e'
  exact e'

end

end HSplitD

#print axioms HSplitD.len_map
#print axioms HSplitD.len_addR
#print axioms HSplitD.len_divLin
#print axioms HSplitD.len_mk
#print axioms HSplitD.len_mulR1
#print axioms HSplitD.len_next
#print axioms HSplitD.splitL_nil
#print axioms HSplitD.splitL_step
#print axioms HSplitD.succ_add'
#print axioms HSplitD.splitL_all
#print axioms HSplitD.nil_of_len
#print axioms HSplitD.too_many
#print axioms HSplitD.coef_cmul
#print axioms HSplitD.too_many_coef
