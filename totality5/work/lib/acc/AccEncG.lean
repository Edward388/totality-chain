/-
  lib/acc/AccEncG.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the concatenated code over any
  finite field (FFData, e.g. GF(2^f) from AccFieldTowerD, whose size is a power of two — no prime in an interval is
  needed). Outer Reed–Solomon at every field element, inner Hadamard on the t-bit code of the value. Bits of y become
  coefficients 0/1 (cfL). Two codewords agree at a point in all 2^t masks if the values are equal and in exactly half
  otherwise (pt_bound), so 2·agr ≤ 2^t·(|F| + #{x : p(x) = p'(x)}) (encG_agr2), and different bit strings of length n
  give codewords of encG (t+1) agreeing in fewer than 2^t·(|F| + n) places (encG_ne).
    cf, cfL, symb, bindR, encG, sumR, len_bindR, len_encG, agr_bindR, pt_bound, sum_pt, sum_bvE, encG_agr2, cfL_inj_allz,
    encG_ne
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAmpScan
import lib.acc.AccFieldTable

namespace LibAccEncG
open DetChain LibRing LibPoly LibAccNWDesign LibAccEwSplit LibAccEwHit LibAccEwParity LibAccHadAgree LibAccNWGen
open LibAccJohnson1 LibAccEncW LibAccFieldTable LibKumTower

section
variable {R : Type} (F : FFData R)

def cf (b : Bool) : R := match b with
  | true => F.K.one
  | false => F.K.zero

def cfL : List Bool → List R
  | [] => []
  | b :: y => cf F b :: cfL y

def symb (t : Nat) (p : List R) (x : R) : List Bool := binT t (enc F (ev F.K p x))

def bindR (f : R → List Bool) : List R → List Bool
  | [] => []
  | x :: xs => f x ++ bindR f xs

def sumR (g : R → Nat) : List R → Nat
  | [] => 0
  | x :: xs => g x + sumR g xs

def encG (t : Nat) (p : List R) : List Bool := bindR (fun x => mpN (fun w => dotB w (symb F t p x)) (cube t)) F.els

def bvE (p p' : List R) (x : R) : Nat := match F.dec (ev F.K p x) (ev F.K p' x) with
  | isTrue _ => 1
  | isFalse _ => 0

theorem len_bindR (f : R → List Bool) (c : Nat) (hf : ∀ x, (f x).length = c) : ∀ xs : List R,
    (bindR f xs).length = xs.length * c
  | [] => (Nat.zero_mul c).symm
  | x :: xs => by
    show (f x ++ bindR f xs).length = (xs.length + 1) * c
    rw [LibAccEncW.len_app, hf x, len_bindR f c hf xs]
    generalize xs.length = l; lib_nat

theorem len_encG (t : Nat) (p : List R) : (encG F t p).length = F.els.length * 2 ^ t := by
  unfold encG
  rw [len_bindR _ (2 ^ t) (fun x => by rw [len_mpN, LibAccEwAvg.len_cube])]

theorem agr_bindR (t : Nat) (p p' : List R) : ∀ xs : List R,
    agr (bindR (fun x => mpN (fun w => dotB w (symb F t p x)) (cube t)) xs)
      (bindR (fun x => mpN (fun w => dotB w (symb F t p' x)) (cube t)) xs)
      = sumR (fun x => cntT (fun w => !xor (dotB w (symb F t p x)) (dotB w (symb F t p' x))) (cube t)) xs
  | [] => rfl
  | x :: xs => by
    show agr (mpN (fun w => dotB w (symb F t p x)) (cube t) ++ bindR (fun x => mpN (fun w => dotB w (symb F t p x)) (cube t)) xs)
        (mpN (fun w => dotB w (symb F t p' x)) (cube t) ++ bindR (fun x => mpN (fun w => dotB w (symb F t p' x)) (cube t)) xs) = _
    rw [agr_app _ _ _ _ (by rw [len_mpN, len_mpN]), agr_mpN, agr_bindR t p p' xs]
    rfl

theorem enc_inj (a b : R) (h : enc F a = enc F b) : a = b := by
  rw [← dec_enc F a, ← dec_enc F b, h]

/-- One outer point: all masks agree on equal values, exactly half otherwise. -/
theorem pt_bound (t : Nat) (hT : F.els.length ≤ 2 ^ t) (p p' : List R) (x : R) :
    2 * cntT (fun w => !xor (dotB w (symb F t p x)) (dotB w (symb F t p' x))) (cube t) ≤ 2 ^ t * (1 + bvE F p p' x) := by
  unfold bvE
  cases hd : F.dec (ev F.K p x) (ev F.K p' x) with
  | isTrue e =>
    show 2 * cntT (fun w => !xor (dotB w (binT t (enc F (ev F.K p x)))) (dotB w (binT t (enc F (ev F.K p' x))))) (cube t) ≤ 2 ^ t * (1 + 1)
    rw [e, had_agree_eq]
    exact Nat.le_of_eq (Nat.mul_comm _ _)
  | isFalse ne =>
    show 2 * cntT (fun w => !xor (dotB w (binT t (enc F (ev F.K p x)))) (dotB w (binT t (enc F (ev F.K p' x))))) (cube t) ≤ 2 ^ t * (1 + 0)
    have hl : (binT t (enc F (ev F.K p x))).length = (binT t (enc F (ev F.K p' x))).length := (len_binT t _).trans (len_binT t _).symm
    have hne : binT t (enc F (ev F.K p x)) ≠ binT t (enc F (ev F.K p' x)) := fun e =>
      ne (enc_inj F _ _ (binT_inj t _ _ (Nat.lt_of_lt_of_le (enc_lt F _) hT) (Nat.lt_of_lt_of_le (enc_lt F _) hT) e))
    have h := had_agree_ne _ _ hl hne
    rw [len_binT] at h
    rw [h]
    exact Nat.le_of_eq (Nat.mul_one _).symm

theorem sum_pt (t : Nat) (hT : F.els.length ≤ 2 ^ t) (p p' : List R) : ∀ xs : List R,
    2 * sumR (fun x => cntT (fun w => !xor (dotB w (symb F t p x)) (dotB w (symb F t p' x))) (cube t)) xs
      ≤ 2 ^ t * (xs.length + sumR (bvE F p p') xs)
  | [] => Nat.le_of_eq (by show 2 * 0 = 2 ^ t * (0 + 0); generalize 2 ^ t = c; lib_nat)
  | x :: xs => by
    have ih := sum_pt t hT p p' xs
    have h1 := pt_bound F t hT p p' x
    show 2 * (cntT (fun w => !xor (dotB w (symb F t p x)) (dotB w (symb F t p' x))) (cube t) + _) ≤ 2 ^ t * ((xs.length + 1) + (bvE F p p' x + sumR (bvE F p p') xs))
    generalize cntT (fun w => !xor (dotB w (symb F t p x)) (dotB w (symb F t p' x))) (cube t) = a at h1 ⊢
    generalize sumR (fun x => cntT (fun w => !xor (dotB w (symb F t p x)) (dotB w (symb F t p' x))) (cube t)) xs = s at ih ⊢
    generalize bvE F p p' x = b at h1 ⊢
    generalize sumR (bvE F p p') xs = u at ih ⊢
    generalize xs.length = l at ih ⊢
    generalize 2 ^ t = c at h1 ih ⊢
    have e1 : 2 * (a + s) = 2 * a + 2 * s := by lib_nat
    have e2 : c * ((l + 1) + (b + u)) = c * (1 + b) + c * (l + u) := by lib_nat
    rw [e1, e2]
    exact Nat.add_le_add h1 ih

theorem sum_bvE (p p' : List R) : ∀ xs : List R, sumR (bvE F p p') xs = (@agr R F.dec F.K p p' xs).length
  | [] => rfl
  | x :: xs => by
    have ih := sum_bvE p p' xs
    show bvE F p p' x + sumR (bvE F p p') xs = (@agr R F.dec F.K p p' (x :: xs)).length
    cases hd : F.dec (ev F.K p x) (ev F.K p' x) with
    | isTrue e =>
      have hb : bvE F p p' x = 1 := by unfold bvE; rw [hd]
      rw [hb, @LibAccNWFq.agr_t R F.dec F.K p p' x xs e, ih]
      exact Nat.add_comm _ _
    | isFalse n =>
      have hb : bvE F p p' x = 0 := by unfold bvE; rw [hd]
      rw [hb, @LibAccNWFq.agr_f R F.dec F.K p p' x xs n, ih]
      exact Nat.zero_add _

theorem encG_agr2 (t : Nat) (hT : F.els.length ≤ 2 ^ t) (p p' : List R) :
    2 * agr (encG F t p) (encG F t p') ≤ 2 ^ t * (F.els.length + (@agr R F.dec F.K p p' F.els).length) := by
  show 2 * agr (bindR (fun x => mpN (fun w => dotB w (symb F t p x)) (cube t)) F.els)
    (bindR (fun x => mpN (fun w => dotB w (symb F t p' x)) (cube t)) F.els) ≤ _
  rw [agr_bindR, ← sum_bvE]
  exact sum_pt F t hT p p' F.els

theorem len_cfL : ∀ y : List Bool, (cfL F y).length = y.length
  | [] => rfl
  | _ :: y => congrArg Nat.succ (len_cfL y)

theorem cf_inj (a b : Bool) (h : cf F a = cf F b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd h.symm F.one_ne
  · exact absurd h F.one_ne
  · rfl

theorem sub_zero_eq (a b : R) (h : F.K.add a (F.K.neg b) = F.K.zero) : a = b := by
  have h1 : F.K.add (F.K.add a (F.K.neg b)) b = b := by rw [h]; exact F.K.zero_add b
  rw [F.K.add_assoc, F.K.add_comm (F.K.neg b) b, F.K.add_neg, F.K.add_comm, F.K.zero_add] at h1
  exact h1

theorem cfL_inj_allz : ∀ (y z : List Bool), y.length = z.length → AllZ F.K (diffP F.K (cfL F y) (cfL F z)) → y = z
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | a :: y, b :: z, h, hz => by
    have hz' : F.K.add (cf F a) (F.K.neg (cf F b)) = F.K.zero ∧ AllZ F.K (diffP F.K (cfL F y) (cfL F z)) := hz
    rw [cf_inj F a b (sub_zero_eq F _ _ hz'.1), cfL_inj_allz y z (Nat.succ.inj h) hz'.2]

/-- **Different bit strings: the codewords agree in fewer than 2^t·(|F| + n) places.** -/
theorem encG_ne (n t : Nat) (hT : F.els.length ≤ 2 ^ (t + 1)) (y z : List Bool) (hy : y.length = n) (hz : z.length = n)
    (hne : y ≠ z) : agr (encG F (t + 1) (cfL F y)) (encG F (t + 1) (cfL F z)) + 1 ≤ 2 ^ t * (F.els.length + n) := by
  have hA := @nw_design R F.dec F.K F.nozd n (cfL F y) (cfL F z) F.els F.dist ((len_cfL F y).trans hy) ((len_cfL F z).trans hz)
    (fun h => hne (cfL_inj_allz F y z (hy.trans hz.symm) h))
  have h2 := encG_agr2 F (t + 1) hT (cfL F y) (cfL F z)
  generalize agr (encG F (t + 1) (cfL F y)) (encG F (t + 1) (cfL F z)) = L at h2 ⊢
  generalize (@agr R F.dec F.K (cfL F y) (cfL F z) F.els).length = A at h2 hA
  generalize F.els.length = N at h2 ⊢
  have hc1 : 1 ≤ 2 ^ t := LibAccEwParam.one_le_pow 2 (by decide) t
  have e2 : 2 ^ (t + 1) * (N + A) = 2 * (2 ^ t * (N + A)) := by
    show 2 ^ t * 2 * (N + A) = _
    generalize 2 ^ t = c; lib_nat
  rw [e2] at h2
  have h3 : L ≤ 2 ^ t * (N + A) := LibAccJohnson2.cancel_mul 2 _ _ (Nat.le_succ 1) h2
  have h4 : 2 ^ t * (N + A) + 1 ≤ 2 ^ t * (N + A) + 2 ^ t := Nat.add_le_add_left hc1 _
  have h5 : 2 ^ t * (N + A) + 2 ^ t = 2 ^ t * (N + (A + 1)) := by generalize 2 ^ t = c; lib_nat
  exact Nat.le_trans (Nat.add_le_add_right h3 1) (Nat.le_trans h4 (Nat.le_trans (Nat.le_of_eq h5)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hA _))))

end

end LibAccEncG

#print axioms LibAccEncG.len_bindR
#print axioms LibAccEncG.len_encG
#print axioms LibAccEncG.agr_bindR
#print axioms LibAccEncG.enc_inj
#print axioms LibAccEncG.pt_bound
#print axioms LibAccEncG.sum_pt
#print axioms LibAccEncG.sum_bvE
#print axioms LibAccEncG.encG_agr2
#print axioms LibAccEncG.len_cfL
#print axioms LibAccEncG.cf_inj
#print axioms LibAccEncG.sub_zero_eq
#print axioms LibAccEncG.cfL_inj_allz
#print axioms LibAccEncG.encG_ne
