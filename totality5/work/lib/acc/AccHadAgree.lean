/-
  lib/acc/AccHadAgree.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha1): the inner code of
  the binary concatenated design. A residue v < 2^t is written in t bits (binT, injective below 2^t); the Hadamard
  codeword of a bit vector u lists the parities dotB w u over all masks w ∈ {0,1}^t. Two different vectors agree on
  exactly half of the masks (par_half of AccEwParity on u ⊕ u'), equal vectors on all of them.
    bitN, binT, len_binT, binT_inj          t-bit binary words of residues
    dot_xor, orL_xor                        parity is linear; u ⊕ u' all false ⇒ u = u'
    cnt_all, had_agree_eq, had_agree_ne     2·#{w : dotB w u = dotB w u'} = 2^t for u ≠ u', = 2^t·… for u = u'
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWHitDes

namespace LibAccHadAgree
open LibMod LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwShift LibAccEwParity LibAccPrgLink LibAccNWRecount

def bitN : Nat → Bool
  | 0 => false
  | _ + 1 => true

def binT : Nat → Nat → List Bool
  | 0, _ => []
  | t + 1, v => bitN (md 2 v) :: binT t (dv 2 v)

theorem len_binT : ∀ t v, (binT t v).length = t
  | 0, _ => rfl
  | t + 1, v => congrArg (· + 1) (len_binT t (dv 2 v))

theorem bitN_inj : ∀ a b : Nat, a < 2 → b < 2 → bitN a = bitN b → a = b
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, _, h => Bool.noConfusion h
  | _ + 1, 0, _, _, h => Bool.noConfusion h
  | a + 1, b + 1, ha, hb, _ => by
    have h1 : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ ha))
    have h2 : b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hb))
    rw [h1, h2]

theorem dv2_lt (t v : Nat) (h : v < 2 ^ (t + 1)) : dv 2 v < 2 ^ t := by
  have s := spec 2 v
  have h1 : 2 * dv 2 v < 2 * 2 ^ t := by
    have h2 : 2 * dv 2 v ≤ v := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq s.symm)
    exact Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le h (Nat.le_of_eq (Nat.mul_comm (2 ^ t) 2)))
  cases Nat.decLt (dv 2 v) (2 ^ t) with
  | isTrue hl => exact hl
  | isFalse hn => exact absurd h1 (Nat.not_lt_of_le (Nat.mul_le_mul_left 2 (Nat.ge_of_not_lt hn)))

theorem binT_inj : ∀ (t v v' : Nat), v < 2 ^ t → v' < 2 ^ t → binT t v = binT t v' → v = v'
  | 0, v, v', h, h', _ => by
    have a : v = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    have b : v' = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h')
    rw [a, b]
  | t + 1, v, v', h, h', e => by
    have e' : bitN (md 2 v) :: binT t (dv 2 v) = bitN (md 2 v') :: binT t (dv 2 v') := e
    have em : md 2 v = md 2 v' := bitN_inj _ _ (md_lt (by decide) v) (md_lt (by decide) v') (List.cons.inj e').1
    have ed : dv 2 v = dv 2 v' := binT_inj t _ _ (dv2_lt t v h) (dv2_lt t v' h') (List.cons.inj e').2
    rw [spec 2 v, spec 2 v', em, ed]

theorem dot_xor : ∀ (w u u' : List Bool), u.length = u'.length → dotB w (xorW u u') = xor (dotB w u) (dotB w u')
  | [], _, _, _ => rfl
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => Nat.noConfusion h
  | _ :: _, _ :: _, [], h => Nat.noConfusion h
  | c :: w, a :: u, b :: u', h => by
    show xor (c && xor a b) (dotB w (xorW u u')) = xor (xor (c && a) (dotB w u)) (xor (c && b) (dotB w u'))
    rw [dot_xor w u u' (Nat.succ.inj h)]
    cases c <;> cases a <;> cases b <;> cases dotB w u <;> cases dotB w u' <;> rfl

theorem orL_xor : ∀ (u u' : List Bool), u.length = u'.length → orL (xorW u u') = false → u = u'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | a :: u, b :: u', h, hz => by
    have hz' : (xor a b || orL (xorW u u')) = false := hz
    have e1 : xor a b = false := by cases hx : xor a b with
      | false => rfl
      | true => rw [hx] at hz'; exact Bool.noConfusion hz'
    have e2 : orL (xorW u u') = false := by rw [e1] at hz'; exact hz'
    have hab : a = b := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion e1
    rw [hab, orL_xor u u' (Nat.succ.inj h) e2]

theorem cnt_all (g : List Bool → Bool) : ∀ l : List (List Bool), (∀ x, x ∈ l → g x = true) → cntT g l = l.length
  | [], _ => rfl
  | x :: l, h => by
    show cntT g l + (match g x with | true => 1 | false => 0) = l.length + 1
    rw [h x (List.Mem.head _), cnt_all g l (fun y hy => h y (List.Mem.tail _ hy))]

/-- equal vectors: every mask agrees. -/
theorem had_agree_eq (t : Nat) (u : List Bool) :
    cntT (fun w => !xor (dotB w u) (dotB w u)) (cube t) = 2 ^ t := by
  rw [cnt_all _ _ (fun w _ => by cases dotB w u <;> rfl), LibAccEwAvg.len_cube]

/-- **different vectors: exactly half of the masks agree.** -/
theorem had_agree_ne (u u' : List Bool) (h : u.length = u'.length) (hne : u ≠ u') :
    2 * cntT (fun w => !xor (dotB w u) (dotB w u')) (cube u.length) = 2 ^ u.length := by
  have hl : (xorW u u').length = u.length := (LibAccEwShift.xor_len u u' h).trans h.symm
  have ho : orL (xorW u u') = true := by
    cases hx : orL (xorW u u') with
    | true => rfl
    | false => exact absurd (orL_xor u u' h hx) hne
  have e : cntT (fun w => !xor (dotB w u) (dotB w u')) (cube u.length) =
      cntT (fun w => !dotB w (xorW u u')) (cube (xorW u u').length) := by
    rw [hl]
    exact cnt_congr _ _ _ (fun w _ => by rw [dot_xor w u u' h])
  rw [e, par_half _ ho, hl]

end LibAccHadAgree

#print axioms LibAccHadAgree.len_binT
#print axioms LibAccHadAgree.bitN_inj
#print axioms LibAccHadAgree.dv2_lt
#print axioms LibAccHadAgree.binT_inj
#print axioms LibAccHadAgree.dot_xor
#print axioms LibAccHadAgree.orL_xor
#print axioms LibAccHadAgree.cnt_all
#print axioms LibAccHadAgree.had_agree_eq
#print axioms LibAccHadAgree.had_agree_ne
