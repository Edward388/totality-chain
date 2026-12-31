/-
  lib/Root20.lean — T46 shared library (G1547c, discriminant −20): the character χ₋₂₀, roots of t² + 5, and inert primes.

    chi20          χ₋₂₀(n) = 1 for n ≡ 1, 3, 7, 9 (mod 20), −1 for n ≡ 11, 13, 17, 19, 0 otherwise
    chi20_cmult    completely multiplicative
    sq_neg5        p = 2(m+1) + 1 prime, χ₋₂₀(p) = 1 ⇒ ∃ x, p ∣ x² + 5      ((−1/p)(5/p) = 1, QR with q = 5)
    split20        χ₋₂₀(p) = 1 ⇒ p = f₁(u, v) or p = f₂(u, v)
    no_root20      χ₋₂₀(p) = −1 ⇒ p ∤ t² + 5 for every t                 (genus characters, Genus20)
    inert20_f1     χ₋₂₀(p) = −1, p ∣ f₁(x, y) ⇒ p ∣ x, p ∣ y
    inert20_f2     χ₋₂₀(p) = −1, p ∣ f₂(x, y) ⇒ p ∣ x, p ∣ y              (2f₂(x, y) = f₁(2x + y, y))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split20
import lib.QR11

namespace LibRoot20
open LibMod LibGcd LibIntBox LibNormPiA LibChi11 LibComp20 LibEulerCrit LibZp

def F20 : Nat → Int
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 1 | 8 => 0 | 9 => 1
  | 10 => 0 | 11 => -1 | 12 => 0 | 13 => -1 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => -1 | 18 => 0 | 19 => -1
  | _ + 20 => 0

def chi20 (n : Nat) : Int := F20 (md 20 n)

def chkMul : Bool := allB 20 (fun u => allB 20 (fun v => ieq (F20 (md 20 (u * v))) (F20 u * F20 v)))

set_option maxRecDepth 100000 in
theorem chkMul_true : chkMul = true := by decide

theorem chi20_mul (x y : Nat) : chi20 (x * y) = chi20 x * chi20 y := by
  unfold chi20
  rw [md_mul (n := 20) (by decide) x y]
  exact eq_of_ieq (allB_spec _ _ (allB_spec _ _ chkMul_true _ (md_lt (n := 20) (by decide) x)) _ (md_lt (n := 20) (by decide) y))

theorem chi20_cmult : LibDirTwist.CMult LibInt.intR chi20 := ⟨rfl, chi20_mul⟩

/-- χ ≠ 0 ⇒ prime to 10; χ = 1 ⇒ residue 1, 3, 7, 9; χ = −1 ⇒ residue 11, 13, 17, 19 -/
def chkZ : Bool := allB 20 (fun r => !(Nat.beq (md 2 r) 0 || Nat.beq (md 5 r) 0) || ieq (F20 r) 0)
def chkP : Bool := allB 20 (fun r => !(ieq (F20 r) (-1)) || !(Nat.beq r 1 || Nat.beq r 9 || Nat.beq r 3 || Nat.beq r 7))
/-- χ = 1 ⇒ (5/p)-value = !(p ≡ 3 mod 4), i.e. legB 5 r = !(r ≡ 3 mod 4) -/
def chkQ : Bool := allB 20 (fun r => !(ieq (F20 r) 1) || (QRChain.legB 5 (md 5 r) == !(Nat.beq (md 4 r) 3)))

set_option maxRecDepth 100000 in
theorem chkZ_true : chkZ = true := by decide
set_option maxRecDepth 100000 in
theorem chkP_true : chkP = true := by decide
set_option maxRecDepth 100000 in
theorem chkQ_true : chkQ = true := by decide

theorem or2 {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := LibGenus20.or2' h

theorem not_true {a : Bool} (h : (!a) = true) : a = false := by cases a <;> first | rfl | exact Bool.noConfusion h

theorem prime_to_10 {n : Nat} (hc : chi20 n ≠ 0) : ¬ 2 ∣ n ∧ ¬ 5 ∣ n := by
  have t := allB_spec _ _ chkZ_true (md 20 n) (md_lt (by decide) n)
  rcases or2 t with h | h
  · have h' := not_true h
    constructor
    · intro hd
      have e : md 2 (md 20 n) = 0 := by rw [← LibGenus20.md2_of_md20]; exact md_zero_of_dvd (by decide) hd
      rw [e] at h'; exact Bool.noConfusion h'
    · intro hd
      have e : md 5 (md 20 n) = 0 := by rw [← LibGenus20.md5_of_md20]; exact md_zero_of_dvd (by decide) hd
      rw [e] at h'
      cases hb : Nat.beq (md 2 (md 20 n)) 0 <;> rw [hb] at h' <;> exact Bool.noConfusion h'
  · exact absurd (LibTheta11.ieq_eq h) hc

theorem md4_of_md20 (p : Nat) : md 4 p = md 4 (md 20 p) := by
  have s := spec 20 p
  have e : p = md 20 p + 4 * (5 * dv 20 p) := by
    have : md 20 p + 4 * (5 * dv 20 p) = 20 * dv 20 p + md 20 p := by lib_nat
    rw [this]; exact s
  conv => lhs; rw [e]
  exact md_add_mul (by decide) _ _

theorem leg5_md (p : Nat) : QRChain.legB 5 p = QRChain.legB 5 (md 5 p) := by
  have hrem : FTAChain.rem 5 p = FTAChain.rem 5 (md 5 p) := by
    rw [show (5 : Nat) = 4 + 1 from rfl, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md, md_md (Nat.succ_pos 4)]
  exact LibQR11.sqS_congr 5 p (md 5 p) hrem 5

theorem ndvd2 {p : Nat} (hP : LibPrimePow.Prime p) (h : ¬ 2 ∣ p) : ¬ p ∣ 2 := fun hd => by
  have p2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
  cases p2.2 p hd with
  | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
  | inr e => exact h ⟨1, by rw [e]⟩

variable (m : Nat)

theorem par_md4 : QRChain.par (m + 1) = Nat.beq (md 4 (k m + 1)) 3 := by
  rcases LibLegNeg.par_split (m + 1) with ⟨h, j, hj⟩ | ⟨h, j, hj⟩
  · rw [h]
    have e : md 4 (k m + 1) = 1 := (md_unique (by decide) (show k m + 1 = 4 * j + 1 by
      show 2 * (m + 1) + 1 = _; rw [hj]; lib_nat)).1
    rw [e]; rfl
  · rw [h]
    have e : md 4 (k m + 1) = 3 := (md_unique (by decide) (show k m + 1 = 4 * j + 3 by
      show 2 * (m + 1) + 1 = _; rw [hj]; lib_nat)).1
    rw [e]; rfl

theorem leg_p5 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 5) (hc : chi20 (k m + 1) = 1) :
    QRChain.legB (k m + 1) 5 = !QRChain.par (m + 1) := by
  have ek : k m + 1 = (m + 1) + (m + 1) + 1 := by show 2 * (m + 1) + 1 = _; lib_nat
  have hP : FTAChain.Pr ((m + 1) + (m + 1) + 1) := by
    rw [← ek]; exact LibLLNum.pr_of_prime1 (k m) (Nat.succ_le_succ (Nat.zero_le _)) hp
  have hQ : FTAChain.Pr (2 + 2 + 1) := LibFTAB.pr_of_isPrimeB (by decide)
  have hne' : m + 1 ≠ 2 := fun e => hne (by rw [ek, e])
  have q := QRChain.qr_law (m + 1) 2 hP hQ hne'
  rw [show (m + 1) * 2 = (m + 1) + (m + 1) by lib_nat, LibQR5.par_double] at q
  have q' : QRChain.legB ((m + 1) + (m + 1) + 1) (2 + 2 + 1) = QRChain.legB (2 + 2 + 1) ((m + 1) + (m + 1) + 1) := by
    cases ha : QRChain.legB ((m + 1) + (m + 1) + 1) (2 + 2 + 1) <;> cases hb : QRChain.legB (2 + 2 + 1) ((m + 1) + (m + 1) + 1) <;>
      rw [ha, hb] at q <;> first | rfl | exact Bool.noConfusion q
  rw [← ek] at q'
  rw [show (5 : Nat) = 2 + 2 + 1 from rfl, q', show 2 + 2 + 1 = 5 from rfl, leg5_md, LibGenus20.md5_of_md20, par_md4 m, md4_of_md20]
  have t := allB_spec _ _ chkQ_true (md 20 (k m + 1)) (md_lt (by decide) _)
  have hi : ieq (F20 (md 20 (k m + 1))) 1 = true := by
    have : F20 (md 20 (k m + 1)) = 1 := hc
    rw [this]; exact ieq_self 1
  rw [hi] at t
  generalize QRChain.legB 5 (md 5 (md 20 (k m + 1))) = A at t ⊢
  generalize Nat.beq (md 4 (md 20 (k m + 1))) 3 = B at t ⊢
  cases A <;> cases B <;> first | rfl | exact Bool.noConfusion t

theorem mk5_ne (hne : k m + 1 ≠ 5) : mk (k m) 5 ≠ (znR (k m)).zero := fun e => by
  have h1 := congrArg Subtype.val e
  have h2 : md (k m + 1) 0 = 0 := md_of_lt (pos (k m)) (pos (k m))
  have h0 : md (k m + 1) 5 = 0 := by rw [← h2]; exact h1
  have hd : k m + 1 ∣ 5 := dvd_of_md_zero h0
  have p5 : LibPrimePow.Prime 5 := LibPrimeB.prime_of_isPrimeB (by decide)
  cases p5.2 _ hd with
  | inl e1 => exact Nat.noConfusion (show 2 * (m + 1) = 0 from Nat.succ.inj e1)
  | inr e1 => exact hne e1

theorem sq_neg5 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 5) (hc : chi20 (k m + 1) = 1) :
    ∃ x : Nat, IDv ((k m + 1 : Nat) : Int) ((x : Int) * x + 5) := by
  have hl := LibLegMul.legB_mul m hp (LibLegNeg.mk_ne m) (mk5_ne m hne)
  rw [LibLegNeg.legB_neg_one m hp, leg_p5 m hp hne hc] at hl
  have ht : QRChain.legB (k m + 1) (k m * 5) = true := by
    rw [hl]; cases QRChain.par (m + 1) <;> rfl
  obtain ⟨x, hx⟩ := (QRChain.legB_iff (k m) (k m * 5)).1 ht
  rw [LibFTAB.rem_eq_md, LibFTAB.rem_eq_md] at hx
  obtain ⟨c, hc'⟩ := LibThue.idv_of_md hx
  refine ⟨x, c + 5, ?_⟩
  have e1 : ((k m * 5 : Nat) : Int) = ((k m : Nat) : Int) * 5 := rfl
  have e2 : ((k m + 1 : Nat) : Int) = ((k m : Nat) : Int) + 1 := rfl
  have e3 : ((x * x : Nat) : Int) = (x : Int) * x := rfl
  rw [e1, e3] at hc'
  rw [e2] at hc' ⊢
  have : (x : Int) * x = ((k m : Nat) : Int) * 5 + (((k m : Nat) : Int) + 1) * c := by
    rw [← hc']; lib_int
  rw [this]; lib_int

theorem split20 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi20 p = 1) :
    ∃ u v : Int, f1 u v = (p : Int) ∨ f2 u v = (p : Int) := by
  have h25 := prime_to_10 (n := p) (by rw [hc]; decide)
  obtain ⟨m, hm⟩ := LibTheta11.odd_prime_k hP (ndvd2 hP h25.1)
  have hp1 : LibZp.Prime1 (LibEulerCrit.k m) := LibPrimeB.prime1_of_prime (hm ▸ hP)
  have hne : k m + 1 ≠ 5 := fun e => h25.2 (by rw [hm, e]; exact ⟨1, rfl⟩)
  obtain ⟨t, ht⟩ := sq_neg5 m hp1 hne (hm ▸ hc)
  rw [← hm] at ht
  exact LibSplit20.rep_of_root20 hP t ht

theorem no_root20 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi20 p = -1) : ∀ t : Int, ¬ IDv (p : Int) (t * t + 5) := by
  intro t ⟨b, hb⟩
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  have h25 := prime_to_10 (n := p) (by rw [hc]; decide)
  obtain ⟨tn, a, ha⟩ := res_nat hp0 t
  have ht : IDv (p : Int) ((tn : Int) * tn + 5) := ⟨b + a * ((tn : Int) + t), by
    have e : (tn : Int) * tn + 5 = (t * t + 5) + ((tn : Int) - t) * ((tn : Int) + t) := by lib_int
    rw [e, hb, ha]; lib_int⟩
  have hres : md 20 p = 1 ∨ md 20 p = 9 ∨ md 20 p = 3 ∨ md 20 p = 7 := by
    obtain ⟨u, v, h | h⟩ := LibSplit20.rep_of_root20 hP tn ht
    · rcases LibGenus20.gen1 h h25.1 h25.2 with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rcases LibGenus20.gen2 h h25.1 h25.2 with e | e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
  have t2 := allB_spec _ _ chkP_true (md 20 p) (md_lt (by decide) p)
  have hi : ieq (F20 (md 20 p)) (-1) = true := by
    have : F20 (md 20 p) = -1 := hc
    rw [this]; exact ieq_self (-1)
  rw [hi] at t2
  have t3 : (Nat.beq (md 20 p) 1 || Nat.beq (md 20 p) 9 || Nat.beq (md 20 p) 3 || Nat.beq (md 20 p) 7) = false := not_true t2
  rcases hres with e | e | e | e <;> rw [e] at t3 <;> exact Bool.noConfusion t3

theorem inert20_f1 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi20 p = -1) :
    ∀ x y : Int, IDv (p : Int) (f1 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases (show IDv (p : Int) y ∨ ¬ IDv (p : Int) y from by
    cases e : dB p y
    · exact Or.inr (fun h => by rw [dB_of hp0 h] at e; exact Bool.noConfusion e)
    · exact Or.inl (dB_true e)) with
  | inl hy =>
    have hx2 : IDv (p : Int) (x * x) := LibNormPiC.idv_eq (idv_lin hN hy 1 (-(5 * y)))
      (by unfold f1; lib_int)
    exact ⟨(euclid_int hP.2 hx2).elim id id, hy⟩
  | inr hy =>
    exfalso
    obtain ⟨w, hw⟩ := inv_mod hP.2 hy
    exact no_root20 hP hc (w * x) (LibNormPiC.idv_eq (idv_lin (LibNormPiC.idv_mul_l (w * w) hN) hw 1 (-(5 * (1 + w * y))))
      (by unfold f1; lib_int))

theorem inert20_f2 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi20 p = -1) :
    ∀ x y : Int, IDv (p : Int) (f2 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have h25 := prime_to_10 (n := p) (by rw [hc]; decide)
  have h1 : IDv (p : Int) (f1 (2 * x + y) y) := LibNormPiC.idv_eq (LibNormPiC.idv_mul_l 2 hN) (by unfold f1 f2; lib_int)
  obtain ⟨h2x, hy⟩ := inert20_f1 hP hc _ _ h1
  have hx2 : IDv (p : Int) (2 * x) := LibNormPiC.idv_eq (idv_lin h2x hy 1 (-1)) (by lib_int)
  cases euclid_int hP.2 (show IDv (p : Int) (2 * x) from hx2) with
  | inl h => exact absurd (idv_natAbs h) (ndvd2 hP h25.1)
  | inr h => exact ⟨h, hy⟩

end LibRoot20

#print axioms LibRoot20.chi20_cmult
#print axioms LibRoot20.sq_neg5
#print axioms LibRoot20.split20
#print axioms LibRoot20.no_root20
#print axioms LibRoot20.inert20_f1
#print axioms LibRoot20.inert20_f2

#print axioms LibRoot20.chkMul_true
#print axioms LibRoot20.chi20_mul
#print axioms LibRoot20.chkZ_true
#print axioms LibRoot20.chkP_true
#print axioms LibRoot20.chkQ_true
#print axioms LibRoot20.or2
#print axioms LibRoot20.not_true
#print axioms LibRoot20.prime_to_10
#print axioms LibRoot20.md4_of_md20
#print axioms LibRoot20.leg5_md
#print axioms LibRoot20.ndvd2
#print axioms LibRoot20.par_md4
#print axioms LibRoot20.leg_p5
#print axioms LibRoot20.mk5_ne
