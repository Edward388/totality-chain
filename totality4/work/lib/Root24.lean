/-
  lib/Root24.lean — T46 shared library (G1552c, discriminant −24): the character χ₋₂₄, roots of t² + 6, and inert primes.

    chi24          χ₋₂₄(n) = 1 for n ≡ 1, 5, 7, 11 (mod 24), −1 for n ≡ 13, 17, 19, 23, 0 otherwise
    chi24_cmult    completely multiplicative
    pw_m2_neg      h = (p − 1)/2 ≡ 2, 3 (mod 4) ⇒ (−2)^h = −1 in 𝔽_p
    legB_m2        (−2/p) = [p ≡ 1, 3 (mod 8)]                      (both directions of the supplementary law)
    legB_3         (3/p) ⊕ (p/3) = [p ≡ 3 (mod 4)]                   (quadratic reciprocity)
    sq_neg6        χ₋₂₄(p) = 1 ⇒ ∃ x, p ∣ x² + 6                      ((−6/p) = (−2/p)(3/p))
    split24        χ₋₂₄(p) = 1 ⇒ p = g₁(u, v) or p = g₂(u, v)
    no_root24      χ₋₂₄(p) = −1 ⇒ p ∤ t² + 6 for every t                 (genus characters, Comp24)
    inert24_g1     χ₋₂₄(p) = −1, p ∣ g₁(x, y) ⇒ p ∣ x, p ∣ y
    inert24_g2     χ₋₂₄(p) = −1, p ∣ g₂(x, y) ⇒ p ∣ x, p ∣ y              (2g₂(x, y) = g₁(2x, y))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split24
import lib.Root20
import lib.Root2

namespace LibRoot24
open LibMod LibGcd LibIntBox LibNormPiA LibChi11 LibComp24 LibEulerCrit LibZp LibRing

def F24 : Nat → Int
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 1 | 8 => 0 | 9 => 0
  | 10 => 0 | 11 => 1 | 12 => 0 | 13 => -1 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => -1 | 18 => 0 | 19 => -1
  | 20 => 0 | 21 => 0 | 22 => 0 | 23 => -1
  | _ + 24 => 0

def chi24 (n : Nat) : Int := F24 (md 24 n)

def chkMul : Bool := allB 24 (fun u => allB 24 (fun v => ieq (F24 (md 24 (u * v))) (F24 u * F24 v)))

set_option maxRecDepth 100000 in
theorem chkMul_true : chkMul = true := by decide

theorem chi24_mul (x y : Nat) : chi24 (x * y) = chi24 x * chi24 y := by
  unfold chi24
  rw [md_mul (n := 24) (by decide) x y]
  exact eq_of_ieq (allB_spec _ _ (allB_spec _ _ chkMul_true _ (md_lt (n := 24) (by decide) x)) _ (md_lt (n := 24) (by decide) y))

theorem chi24_cmult : LibDirTwist.CMult LibInt.intR chi24 := ⟨rfl, chi24_mul⟩

/-- χ ≠ 0 ⇒ prime to 6; χ = −1 ⇒ residue not 1, 5, 7, 11;
    χ = 1 ⇒ [r ≡ 1, 3 (8)] == ([r ≡ 3 (4)] ⊕ (r/3)) -/
def chkZ : Bool := allB 24 (fun r => !(Nat.beq (md 2 r) 0 || Nat.beq (md 3 r) 0) || ieq (F24 r) 0)
def chkP : Bool := allB 24 (fun r => !(ieq (F24 r) (-1)) || !(Nat.beq r 1 || Nat.beq r 7 || Nat.beq r 5 || Nat.beq r 11))
def chkQ : Bool := allB 24 (fun r => !(ieq (F24 r) 1) ||
  ((Nat.beq (md 8 r) 1 || Nat.beq (md 8 r) 3) == QRChain.bx (Nat.beq (md 4 r) 3) (QRChain.legB 3 (md 3 r))))

set_option maxRecDepth 100000 in
theorem chkZ_true : chkZ = true := by decide
set_option maxRecDepth 100000 in
theorem chkP_true : chkP = true := by decide
set_option maxRecDepth 100000 in
theorem chkQ_true : chkQ = true := by decide

theorem prime_to_6 {n : Nat} (hc : chi24 n ≠ 0) : ¬ 2 ∣ n ∧ ¬ 3 ∣ n := by
  have t := allB_spec _ _ chkZ_true (md 24 n) (md_lt (by decide) n)
  rcases LibRoot20.or2 t with h | h
  · have h' := LibRoot20.not_true h
    constructor
    · intro hd
      have e : md 2 (md 24 n) = 0 := by rw [← md2_of_md24]; exact md_zero_of_dvd (by decide) hd
      rw [e] at h'; exact Bool.noConfusion h'
    · intro hd
      have e : md 3 (md 24 n) = 0 := by rw [← md3_of_md24]; exact md_zero_of_dvd (by decide) hd
      rw [e] at h'
      cases hb : Nat.beq (md 2 (md 24 n)) 0 <;> rw [hb] at h' <;> exact Bool.noConfusion h'
  · exact absurd (LibTheta11.ieq_eq h) hc

theorem md8_of_md24 (p : Nat) : md 8 p = md 8 (md 24 p) := by
  have s := spec 24 p
  have e : p = md 24 p + 8 * (3 * dv 24 p) := by
    have : md 24 p + 8 * (3 * dv 24 p) = 24 * dv 24 p + md 24 p := by lib_nat
    rw [this]; exact s
  conv => lhs; rw [e]
  exact md_add_mul (by decide) _ _

theorem md4_of_md24 (p : Nat) : md 4 p = md 4 (md 24 p) := by
  have s := spec 24 p
  have e : p = md 24 p + 4 * (6 * dv 24 p) := by
    have : md 24 p + 4 * (6 * dv 24 p) = 24 * dv 24 p + md 24 p := by lib_nat
    rw [this]; exact s
  conv => lhs; rw [e]
  exact md_add_mul (by decide) _ _

theorem leg3_md (p : Nat) : QRChain.legB 3 p = QRChain.legB 3 (md 3 p) := by
  have hrem : FTAChain.rem 3 p = FTAChain.rem 3 (md 3 p) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md, md_md (Nat.succ_pos 2)]
  exact LibQR11.sqS_congr 3 p (md 3 p) hrem 3

variable (m : Nat)

theorem neg_ne_one (h2 : 2 ≤ m + 1) : (znR (k m)).neg (znR (k m)).one ≠ (znR (k m)).one := fun e => by
  have c := LibGaussTwo2.cast_ne (m + 1) 2 (by decide) h2
  apply c
  show (znR (k m)).add (znR (k m)).one ((znR (k m)).add (znR (k m)).one (znR (k m)).zero) = (znR (k m)).zero
  have e2 : (znR (k m)).add (znR (k m)).one ((znR (k m)).add (znR (k m)).one (znR (k m)).zero)
      = (znR (k m)).add (znR (k m)).one ((znR (k m)).neg (znR (k m)).one) := by rw [e]; lib_ring
  rw [e2]; lib_ring

theorem pw_m2_neg (hp : Prime1 (k m)) (hc : (∃ b, m + 1 = 4 * b + 2) ∨ (∃ b, m + 1 = 4 * b + 3)) :
    pw (znR (k m)) ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) (castN (znR (k m)) 2)) (m + 1)
      = (znR (k m)).neg (znR (k m)).one := by
  rw [LibCentralBinom2.pw_mul]
  rcases hc with ⟨b, hb⟩ | ⟨b, hb⟩
  · have e1 := LibWilson.pw_neg_one_even (znR (k m)) (2 * b + 1)
    rw [show 2 * (2 * b + 1) = m + 1 by rw [hb]; lib_nat] at e1
    have hpos : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have e2 := LibGaussTwo2.two_pow_even (m + 1) hp (2 * b + 1) (by rw [hb]; lib_nat) hpos
    have e3 := LibLegJac.pw_neg_one_odd m b
    rw [e1]
    show (znR (k m)).mul (znR (k m)).one (pw (znR (2 * (m + 1))) (castN (znR (2 * (m + 1))) 2) (m + 1)) = _
    rw [e2]
    show (znR (k m)).mul (znR (k m)).one (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (2 * b + 1)) = _
    rw [e3]; lib_ring
  · have e1 := LibLegJac.pw_neg_one_odd m (2 * b + 1)
    rw [show 2 * (2 * b + 1) + 1 = m + 1 by rw [hb]; lib_nat] at e1
    have e2 := LibGaussTwo2.two_pow_odd (m + 1) hp (2 * b + 1) (by rw [hb]; lib_nat)
    have e3 := LibWilson.pw_neg_one_even (znR (k m)) (b + 1)
    rw [show 2 * b + 1 + 1 = 2 * (b + 1) by lib_nat] at e2
    rw [e1]
    show (znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) (pw (znR (2 * (m + 1))) (castN (znR (2 * (m + 1))) 2) (m + 1)) = _
    rw [e2]
    show (znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (2 * (b + 1))) = _
    rw [e3]; lib_ring

theorem pw_zero_succ (n : Nat) : pw (znR (k m)) (znR (k m)).zero (n + 1) = (znR (k m)).zero := by
  show (znR (k m)).mul (pw (znR (k m)) (znR (k m)).zero n) (znR (k m)).zero = _; lib_ring

theorem neg_one_ne_zero : (znR (k m)).neg (znR (k m)).one ≠ (znR (k m)).zero := fun e => by
  apply LibGaussTwo2.one_ne (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  show (znR (k m)).one = (znR (k m)).zero
  have : (znR (k m)).one = (znR (k m)).neg ((znR (k m)).neg (znR (k m)).one) := by lib_ring
  rw [this, e]; lib_ring

theorem legB_m2_true (hp : Prime1 (k m)) (hc : (∃ b, m + 1 = 4 * b) ∨ (∃ b, m + 1 = 4 * b + 1)) :
    QRChain.legB (k m + 1) (k m * 2) = true := by
  have hpw := LibRoot2.pw_m2 m hp hc
  have ha : mk (k m) (k m * 2) ≠ (znR (k m)).zero := fun e => by
    rw [LibRoot2.mk_m2 m] at e
    rw [e, pw_zero_succ] at hpw
    exact LibGaussTwo2.one_ne (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hpw.symm
  have hcr := (euler_criterion m hp (mk (k m) (k m * 2)) ha).1 (by rw [LibRoot2.mk_m2 m]; exact hpw)
  exact (LibLegMul.legB_sq_iff m (k m * 2)).2 hcr

theorem mk_m2_ne (hp : Prime1 (k m)) (hc : (∃ b, m + 1 = 4 * b + 2) ∨ (∃ b, m + 1 = 4 * b + 3)) :
    mk (k m) (k m * 2) ≠ (znR (k m)).zero := fun e => by
  have hpw := pw_m2_neg m hp hc
  rw [← LibRoot2.mk_m2 m, e, pw_zero_succ] at hpw
  exact neg_one_ne_zero m hpw.symm

theorem legB_m2_false (hp : Prime1 (k m)) (hc : (∃ b, m + 1 = 4 * b + 2) ∨ (∃ b, m + 1 = 4 * b + 3)) :
    QRChain.legB (k m + 1) (k m * 2) = false := by
  cases ht : QRChain.legB (k m + 1) (k m * 2) with
  | false => rfl
  | true =>
    exfalso
    have hsq := (LibLegMul.legB_sq_iff m (k m * 2)).1 ht
    have hpw := (euler_criterion m hp (mk (k m) (k m * 2)) (mk_m2_ne m hp hc)).2 hsq
    rw [LibRoot2.mk_m2 m, pw_m2_neg m hp hc] at hpw
    have h2 : 2 ≤ m + 1 := by
      rcases hc with ⟨b, hb⟩ | ⟨b, hb⟩ <;> rw [hb]
      · exact Nat.le_add_left 2 (4 * b)
      · exact Nat.le_trans (by decide) (Nat.le_add_left 3 (4 * b))
    exact neg_ne_one m h2 hpw

theorem mk_m2_ne_pos (hp : Prime1 (k m)) (hc : (∃ b, m + 1 = 4 * b) ∨ (∃ b, m + 1 = 4 * b + 1)) :
    mk (k m) (k m * 2) ≠ (znR (k m)).zero := fun e => by
  have hpw := LibRoot2.pw_m2 m hp hc
  rw [← LibRoot2.mk_m2 m, e, pw_zero_succ] at hpw
  exact LibGaussTwo2.one_ne (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hpw.symm

theorem mk_m2_ne' (hp : Prime1 (k m)) : mk (k m) (k m * 2) ≠ (znR (k m)).zero := by
  have s := spec 4 (m + 1)
  have hr := md_lt (n := 4) (by decide) (m + 1)
  generalize md 4 (m + 1) = r at s hr
  generalize dv 4 (m + 1) = b at s
  match r, hr with
  | 0, _ => exact mk_m2_ne_pos m hp (Or.inl ⟨b, s⟩)
  | 1, _ => exact mk_m2_ne_pos m hp (Or.inr ⟨b, s⟩)
  | 2, _ => exact mk_m2_ne m hp (Or.inl ⟨b, s⟩)
  | 3, _ => exact mk_m2_ne m hp (Or.inr ⟨b, s⟩)
  | r + 4, h => exact absurd h (fun h' => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 r) h'))

/-- The second supplementary law for −2, both directions. -/
theorem legB_m2 (hp : Prime1 (k m)) :
    QRChain.legB (k m + 1) (k m * 2) = (Nat.beq (md 8 (k m + 1)) 1 || Nat.beq (md 8 (k m + 1)) 3) := by
  have s := spec 4 (m + 1)
  have hr := md_lt (n := 4) (by decide) (m + 1)
  generalize md 4 (m + 1) = r at s hr
  generalize dv 4 (m + 1) = b at s
  have ek : ∀ c, m + 1 = 4 * b + c → k m + 1 = 8 * b + (2 * c + 1) := fun c hc => by
    show 2 * (m + 1) + 1 = _; rw [hc]; lib_nat
  match r, hr with
  | 0, _ =>
    rw [legB_m2_true m hp (Or.inl ⟨b, s⟩), (md_unique (by decide) (ek 0 s)).1]; rfl
  | 1, _ =>
    rw [legB_m2_true m hp (Or.inr ⟨b, s⟩), (md_unique (by decide) (ek 1 s)).1]; rfl
  | 2, _ =>
    rw [legB_m2_false m hp (Or.inl ⟨b, s⟩), (md_unique (by decide) (ek 2 s)).1]; rfl
  | 3, _ =>
    rw [legB_m2_false m hp (Or.inr ⟨b, s⟩), (md_unique (by decide) (ek 3 s)).1]; rfl
  | r + 4, h => exact absurd h (fun h' => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 r) h'))

theorem bx_solve {L B P : Bool} (h : QRChain.bx L B = P) : L = QRChain.bx P B := by
  cases L <;> cases B <;> cases P <;> first | rfl | exact Bool.noConfusion h

/-- Quadratic reciprocity with q = 3. -/
theorem legB_3 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 3) :
    QRChain.legB (k m + 1) 3 = QRChain.bx (Nat.beq (md 4 (k m + 1)) 3) (QRChain.legB 3 (md 3 (k m + 1))) := by
  have ek : k m + 1 = (m + 1) + (m + 1) + 1 := by show 2 * (m + 1) + 1 = _; lib_nat
  have hP : FTAChain.Pr ((m + 1) + (m + 1) + 1) := by
    rw [← ek]; exact LibLLNum.pr_of_prime1 (k m) (Nat.succ_le_succ (Nat.zero_le _)) hp
  have hQ : FTAChain.Pr (1 + 1 + 1) := LibFTAB.pr_of_isPrimeB (by decide)
  have hne' : m + 1 ≠ 1 := fun e => hne (by rw [ek, e])
  have q := QRChain.qr_law (m + 1) 1 hP hQ hne'
  rw [show (m + 1) * 1 = m + 1 by lib_nat, ← ek, show 1 + 1 + 1 = 3 from rfl] at q
  rw [bx_solve q, LibRoot20.par_md4 m, ← leg3_md]

theorem mk3_ne (hne : k m + 1 ≠ 3) : mk (k m) 3 ≠ (znR (k m)).zero := fun e => by
  have h1 := congrArg Subtype.val e
  have h2 : md (k m + 1) 0 = 0 := md_of_lt (pos (k m)) (pos (k m))
  have h0 : md (k m + 1) 3 = 0 := by rw [← h2]; exact h1
  have hd : k m + 1 ∣ 3 := dvd_of_md_zero h0
  have p3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
  cases p3.2 _ hd with
  | inl e1 => exact Nat.noConfusion (show 2 * (m + 1) = 0 from Nat.succ.inj e1)
  | inr e1 => exact hne e1

theorem sq_neg6 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 3) (hc : chi24 (k m + 1) = 1) :
    ∃ x : Nat, IDv ((k m + 1 : Nat) : Int) ((x : Int) * x + 6) := by
  have hl := LibLegMul.legB_mul m hp (mk_m2_ne' m hp) (mk3_ne m hne)
  rw [legB_m2 m hp, legB_3 m hp hne, md8_of_md24, md4_of_md24, md3_of_md24] at hl
  have t := allB_spec _ _ chkQ_true (md 24 (k m + 1)) (md_lt (by decide) _)
  have hi : ieq (F24 (md 24 (k m + 1))) 1 = true := by
    have : F24 (md 24 (k m + 1)) = 1 := hc
    rw [this]; exact ieq_self 1
  rw [hi] at t
  have ht : QRChain.legB (k m + 1) (k m * 2 * 3) = true := by
    rw [hl]; exact t
  obtain ⟨x, hx⟩ := (QRChain.legB_iff (k m) (k m * 2 * 3)).1 ht
  rw [LibFTAB.rem_eq_md, LibFTAB.rem_eq_md] at hx
  obtain ⟨c, hc'⟩ := LibThue.idv_of_md hx
  refine ⟨x, c + 6, ?_⟩
  have e1 : ((k m * 2 * 3 : Nat) : Int) = ((k m : Nat) : Int) * 6 := by
    show ((k m : Nat) : Int) * 2 * 3 = _; lib_int
  have e2 : ((k m + 1 : Nat) : Int) = ((k m : Nat) : Int) + 1 := rfl
  have e3 : ((x * x : Nat) : Int) = (x : Int) * x := rfl
  rw [e1, e3] at hc'
  rw [e2] at hc' ⊢
  have : (x : Int) * x = ((k m : Nat) : Int) * 6 + (((k m : Nat) : Int) + 1) * c := by
    rw [← hc']; lib_int
  rw [this]; lib_int

theorem split24 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi24 p = 1) :
    ∃ u v : Int, g1 u v = (p : Int) ∨ g2 u v = (p : Int) := by
  have h23 := prime_to_6 (n := p) (by rw [hc]; decide)
  obtain ⟨m, hm⟩ := LibTheta11.odd_prime_k hP (LibRoot20.ndvd2 hP h23.1)
  have hp1 : LibZp.Prime1 (LibEulerCrit.k m) := LibPrimeB.prime1_of_prime (hm ▸ hP)
  have hne : k m + 1 ≠ 3 := fun e => h23.2 (by rw [hm, e]; exact ⟨1, rfl⟩)
  obtain ⟨t, ht⟩ := sq_neg6 m hp1 hne (hm ▸ hc)
  rw [← hm] at ht
  exact LibSplit24.rep_of_root24 hP t ht

theorem no_root24 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi24 p = -1) : ∀ t : Int, ¬ IDv (p : Int) (t * t + 6) := by
  intro t ⟨b, hb⟩
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  have h23 := prime_to_6 (n := p) (by rw [hc]; decide)
  obtain ⟨tn, a, ha⟩ := res_nat hp0 t
  have ht : IDv (p : Int) ((tn : Int) * tn + 6) := ⟨b + a * ((tn : Int) + t), by
    have e : (tn : Int) * tn + 6 = (t * t + 6) + ((tn : Int) - t) * ((tn : Int) + t) := by lib_int
    rw [e, hb, ha]; lib_int⟩
  have hres : md 24 p = 1 ∨ md 24 p = 7 ∨ md 24 p = 5 ∨ md 24 p = 11 := by
    obtain ⟨u, v, h | h⟩ := LibSplit24.rep_of_root24 hP tn ht
    · rcases gen1 h h23.1 h23.2 with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rcases gen2 h h23.1 h23.2 with e | e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
  have t2 := allB_spec _ _ chkP_true (md 24 p) (md_lt (by decide) p)
  have hi : ieq (F24 (md 24 p)) (-1) = true := by
    have : F24 (md 24 p) = -1 := hc
    rw [this]; exact ieq_self (-1)
  rw [hi] at t2
  have t3 : (Nat.beq (md 24 p) 1 || Nat.beq (md 24 p) 7 || Nat.beq (md 24 p) 5 || Nat.beq (md 24 p) 11) = false :=
    LibRoot20.not_true t2
  rcases hres with e | e | e | e <;> rw [e] at t3 <;> exact Bool.noConfusion t3

theorem inert24_g1 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi24 p = -1) :
    ∀ x y : Int, IDv (p : Int) (g1 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases (show IDv (p : Int) y ∨ ¬ IDv (p : Int) y from by
    cases e : dB p y
    · exact Or.inr (fun h => by rw [dB_of hp0 h] at e; exact Bool.noConfusion e)
    · exact Or.inl (dB_true e)) with
  | inl hy =>
    have hx2 : IDv (p : Int) (x * x) := LibNormPiC.idv_eq (idv_lin hN hy 1 (-(6 * y)))
      (by unfold g1; lib_int)
    exact ⟨(euclid_int hP.2 hx2).elim id id, hy⟩
  | inr hy =>
    exfalso
    obtain ⟨w, hw⟩ := inv_mod hP.2 hy
    exact no_root24 hP hc (w * x) (LibNormPiC.idv_eq (idv_lin (LibNormPiC.idv_mul_l (w * w) hN) hw 1 (-(6 * (1 + w * y))))
      (by unfold g1; lib_int))

theorem inert24_g2 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi24 p = -1) :
    ∀ x y : Int, IDv (p : Int) (g2 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have h23 := prime_to_6 (n := p) (by rw [hc]; decide)
  have h1 : IDv (p : Int) (g1 (2 * x) y) := LibNormPiC.idv_eq (LibNormPiC.idv_mul_l 2 hN) (by unfold g1 g2; lib_int)
  obtain ⟨h2x, hy⟩ := inert24_g1 hP hc _ _ h1
  cases euclid_int hP.2 (show IDv (p : Int) (2 * x) from h2x) with
  | inl h => exact absurd (idv_natAbs h) (LibRoot20.ndvd2 hP h23.1)
  | inr h => exact ⟨h, hy⟩

end LibRoot24

#print axioms LibRoot24.chi24_cmult
#print axioms LibRoot24.legB_m2
#print axioms LibRoot24.legB_3
#print axioms LibRoot24.sq_neg6
#print axioms LibRoot24.split24
#print axioms LibRoot24.no_root24
#print axioms LibRoot24.inert24_g1
#print axioms LibRoot24.inert24_g2

#print axioms LibRoot24.chkMul_true
#print axioms LibRoot24.chi24_mul
#print axioms LibRoot24.chkZ_true
#print axioms LibRoot24.chkP_true
#print axioms LibRoot24.chkQ_true
#print axioms LibRoot24.prime_to_6
#print axioms LibRoot24.md8_of_md24
#print axioms LibRoot24.md4_of_md24
#print axioms LibRoot24.leg3_md
#print axioms LibRoot24.neg_ne_one
#print axioms LibRoot24.pw_m2_neg
#print axioms LibRoot24.pw_zero_succ
#print axioms LibRoot24.neg_one_ne_zero
#print axioms LibRoot24.legB_m2_true
#print axioms LibRoot24.mk_m2_ne
#print axioms LibRoot24.legB_m2_false
#print axioms LibRoot24.mk_m2_ne_pos
#print axioms LibRoot24.mk_m2_ne'
#print axioms LibRoot24.bx_solve
#print axioms LibRoot24.mk3_ne
