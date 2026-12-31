/-
  lib/Root88.lean — T46 shared library (G1574b, discriminant −88): genus characters ψ₁ = χ₈ (even), ψ₂ = χ₋₁₁ of
  g₁ = x² + 22y² = gd1 11 and g₂ = 2x² + 11y² = gd2 11, the character χ₋₈₈ = χ₈·χ₋₁₁, roots of t² + 22, inert primes.

    chi88, chi88_cmult   χ₋₈₈ = χ₈ χ₋₁₁, completely multiplicative
    gen_modD             residue table mod N with a "bad" divisor D ∣ N gives the genus value on p with D ∤ p
    gen1, gen2           g₁(x, y) = p (p odd, 11 ∤ p) ⇒ χ₈(p) = χ₋₁₁(p) = 1;  g₂ ⇒ both −1
    prime_to_22          χ₋₈₈(n) ≠ 0 ⇒ 2 ∤ n, 11 ∤ n
    legB_11              (11/p) = [p ≡ 3 mod 4] ⊕ (p/11)          (quadratic reciprocity, 11 ≡ 3 mod 4)
    sq_neg22             χ₋₈₈(p) = 1 ⇒ ∃ x, p ∣ x² + 22            ((−22/p) = (−2/p)(11/p))
    split88              χ₋₈₈(p) = 1 ⇒ p = g₁(u, v) or g₂(u, v)
    no_root88            χ₋₈₈(p) = −1 ⇒ p ∤ t² + 22
    inert88_g1/g2        χ₋₈₈(p) = −1, p ∣ g(x, y) ⇒ p ∣ x, p ∣ y
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split88
import lib.Root40
import lib.Root35
import lib.Theta24D

namespace LibRoot88
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibChi11 LibPairDiag LibEulerCrit LibZp LibRing

def chi88 (n : Nat) : Int := LibTheta24D.chi8 n * LibChi11.chi11 n

theorem chi88_cmult : LibDirTwist.CMult LibInt.intR chi88 := ⟨rfl, fun x y => by
  have a : LibTheta24D.chi8 (x * y) = LibTheta24D.chi8 x * LibTheta24D.chi8 y := LibTheta24D.chi8_cmult.2 x y
  have b : LibChi11.chi11 (x * y) = LibChi11.chi11 x * LibChi11.chi11 y := LibChi11.chi11_cmult.2 x y
  show chi88 (x * y) = chi88 x * chi88 y
  unfold chi88; rw [a, b]; lib_int⟩

/-- A residue table mod N for a form, with bad divisor D ∣ N, gives the genus value on represented p with D ∤ p. -/
theorem gen_modD (N D : Nat) (hN : 0 < N) (_hD : 0 < D) (hND : ∀ n, md D n = md D (md N n)) (T : Nat → Int) (c : Int)
    (g : Nat → Nat → Nat) (G : Int → Int → Int) (hcast : ∀ r s : Nat, ((g r s : Nat) : Int) = G r s)
    (hsh : ∀ (r s A B : Int), IDv (N : Int) (G (r + (N : Int) * A) (s + (N : Int) * B) - G r s))
    (tab : allB N (fun a => allB N (fun b => Nat.beq (md D (md N (g a b))) 0 || ieq (T (md N (g a b))) c)) = true)
    {x y : Int} {p : Nat} (h : G x y = (p : Int)) (hp : ¬ D ∣ p) : T (md N p) = c := by
  obtain ⟨r, A, hr, hx⟩ := LibComp35.resN hN x
  obtain ⟨s, B, hs, hy⟩ := LibComp35.resN hN y
  have hd : IDv (N : Int) ((p : Int) - ((g r s : Nat) : Int)) := by
    rw [hcast, ← h, hx, hy]; exact hsh r s A B
  have e := LibChi11.md_eq_of_idv hN hd
  have t : (Nat.beq (md D (md N (g r s))) 0 || ieq (T (md N (g r s))) c) = true := allB_spec _ _ (allB_spec _ _ tab r hr) s hs
  rcases LibGenus20.or2' t with h' | h'
  · exact absurd (dvd_of_md_zero (by rw [hND, e]; exact Nat.eq_of_beq_eq_true h')) hp
  · rw [e]; exact eq_of_ieq h'

def g2N (a b : Nat) : Nat := 2 * (a * a) + 11 * (b * b)

theorem cast_g2N (r s : Nat) : ((g2N r s : Nat) : Int) = gd2 11 (r : Int) (s : Int) := by
  show 2 * ((r * r : Nat) : Int) + 11 * ((s * s : Nat) : Int) = _
  unfold gd2; rw [LibGenus20.cast_mul', LibGenus20.cast_mul']

theorem sh1 (N : Nat) (r s A B : Int) : IDv (N : Int) (gd1 11 (r + (N : Int) * A) (s + (N : Int) * B) - gd1 11 r s) :=
  ⟨2 * (r * A) + (N : Int) * (A * A) + 22 * (2 * (s * B) + (N : Int) * (B * B)), by unfold gd1; lib_int⟩
theorem sh2 (N : Nat) (r s A B : Int) : IDv (N : Int) (gd2 11 (r + (N : Int) * A) (s + (N : Int) * B) - gd2 11 r s) :=
  ⟨2 * (2 * (r * A) + (N : Int) * (A * A)) + 11 * (2 * (s * B) + (N : Int) * (B * B)), by unfold gd2; lib_int⟩

def t18 : Bool := allB 8 (fun a => allB 8 (fun b => Nat.beq (md 2 (md 8 (LibSplit88.g1N a b))) 0 || ieq (LibTheta24D.F8 (md 8 (LibSplit88.g1N a b))) 1))
def t111 : Bool := allB 11 (fun a => allB 11 (fun b => Nat.beq (md 11 (md 11 (LibSplit88.g1N a b))) 0 || ieq (LibChi11.F11 (md 11 (LibSplit88.g1N a b))) 1))
def t28 : Bool := allB 8 (fun a => allB 8 (fun b => Nat.beq (md 2 (md 8 (g2N a b))) 0 || ieq (LibTheta24D.F8 (md 8 (g2N a b))) (-1)))
def t211 : Bool := allB 11 (fun a => allB 11 (fun b => Nat.beq (md 11 (md 11 (g2N a b))) 0 || ieq (LibChi11.F11 (md 11 (g2N a b))) (-1)))

set_option maxRecDepth 100000 in
theorem t18_true : t18 = true := by decide
set_option maxRecDepth 100000 in
theorem t111_true : t111 = true := by decide
set_option maxRecDepth 100000 in
theorem t28_true : t28 = true := by decide
set_option maxRecDepth 100000 in
theorem t211_true : t211 = true := by decide

theorem md2_8 (n : Nat) : md 2 n = md 2 (md 8 n) := LibRoot15.md_of_md_mul 2 4 n (by decide)
theorem md11_11 (n : Nat) : md 11 n = md 11 (md 11 n) := (md_md (Nat.succ_pos 10) n).symm

theorem gen1 {x y : Int} {p : Nat} (h : gd1 11 x y = (p : Int)) (h2 : ¬ 2 ∣ p) (h11 : ¬ 11 ∣ p) :
    LibTheta24D.chi8 p = 1 ∧ LibChi11.chi11 p = 1 :=
  ⟨gen_modD 8 2 (by decide) (by decide) md2_8 LibTheta24D.F8 1 LibSplit88.g1N (gd1 11) LibSplit88.cast_g1N (sh1 8) t18_true h h2,
   gen_modD 11 11 (by decide) (by decide) md11_11 LibChi11.F11 1 LibSplit88.g1N (gd1 11) LibSplit88.cast_g1N (sh1 11) t111_true h h11⟩

theorem gen2 {x y : Int} {p : Nat} (h : gd2 11 x y = (p : Int)) (h2 : ¬ 2 ∣ p) (h11 : ¬ 11 ∣ p) :
    LibTheta24D.chi8 p = -1 ∧ LibChi11.chi11 p = -1 :=
  ⟨gen_modD 8 2 (by decide) (by decide) md2_8 LibTheta24D.F8 (-1) g2N (gd2 11) cast_g2N (sh2 8) t28_true h h2,
   gen_modD 11 11 (by decide) (by decide) md11_11 LibChi11.F11 (-1) g2N (gd2 11) cast_g2N (sh2 11) t211_true h h11⟩

def chkZ8 : Bool := allB 8 (fun r => !(Nat.beq (md 2 r) 0) || ieq (LibTheta24D.F8 r) 0)
theorem chkZ8_true : chkZ8 = true := by decide

theorem prime_to_22 {n : Nat} (hc : chi88 n ≠ 0) : ¬ 2 ∣ n ∧ ¬ 11 ∣ n := by
  refine ⟨fun hd => hc ?_, fun hd => hc ?_⟩
  · have t := allB_spec _ _ chkZ8_true (md 8 n) (md_lt (by decide) n)
    have e : md 2 (md 8 n) = 0 := by rw [← md2_8]; exact md_zero_of_dvd (by decide) hd
    rw [e] at t
    have : LibTheta24D.chi8 n = 0 := eq_of_ieq t
    unfold chi88; rw [this]; lib_int
  · have e : md 11 n = 0 := md_zero_of_dvd (by decide) hd
    have : LibChi11.chi11 n = 0 := by unfold LibChi11.chi11; rw [e]; rfl
    unfold chi88; rw [this]; lib_int

/-! ### Quadratic reciprocity with 11 and roots of t² + 22 -/

theorem P11 : LibPrimePow.Prime 11 := LibSplit88.P11

theorem leg11_md (p : Nat) : QRChain.legB 11 p = QRChain.legB 11 (md 11 p) := by
  have hrem : FTAChain.rem 11 p = FTAChain.rem 11 (md 11 p) := by
    rw [show (11 : Nat) = 10 + 1 from rfl, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md, md_md (Nat.succ_pos 10)]
  exact LibQR11.sqS_congr 11 p (md 11 p) hrem 11

variable (m : Nat)

theorem par5 (n : Nat) : QRChain.par (n * 5) = QRChain.par n := by
  rw [show n * 5 = ((n + n) + (n + n)) + n by lib_nat, QRChain.par_add, QRChain.par_add, LibQR5.par_double]; rfl

/-- Quadratic reciprocity with q = 11. -/
theorem legB_11 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 11) :
    QRChain.legB (k m + 1) 11 = QRChain.bx (Nat.beq (md 4 (k m + 1)) 3) (QRChain.legB 11 (md 11 (k m + 1))) := by
  have ek : k m + 1 = (m + 1) + (m + 1) + 1 := by show 2 * (m + 1) + 1 = _; lib_nat
  have hP : FTAChain.Pr ((m + 1) + (m + 1) + 1) := by
    rw [← ek]; exact LibLLNum.pr_of_prime1 (k m) (Nat.succ_le_succ (Nat.zero_le _)) hp
  have hQ : FTAChain.Pr (5 + 5 + 1) := LibFTAB.pr_of_isPrimeB (by decide)
  have hne' : m + 1 ≠ 5 := fun e => hne (by rw [ek, e])
  have q := QRChain.qr_law (m + 1) 5 hP hQ hne'
  rw [par5, ← ek, show 5 + 5 + 1 = 11 from rfl] at q
  rw [LibRoot24.bx_solve q, LibRoot20.par_md4 m, ← leg11_md]

theorem mk11_ne (hne : k m + 1 ≠ 11) : mk (k m) 11 ≠ (znR (k m)).zero := fun e => by
  have h1 := congrArg Subtype.val e
  have h2 : md (k m + 1) 0 = 0 := md_of_lt (pos (k m)) (pos (k m))
  have h0 : md (k m + 1) 11 = 0 := by rw [← h2]; exact h1
  have hd : k m + 1 ∣ 11 := dvd_of_md_zero h0
  cases P11.2 _ hd with
  | inl e1 => exact Nat.noConfusion (show 2 * (m + 1) = 0 from Nat.succ.inj e1)
  | inr e1 => exact hne e1

def chkQ : Bool := allB 88 (fun r => !(ieq (LibTheta24D.F8 (md 8 r) * LibChi11.F11 (md 11 r)) 1) || Nat.beq (md 2 r) 0 ||
  ((Nat.beq (md 8 r) 1 || Nat.beq (md 8 r) 3) == QRChain.bx (Nat.beq (md 4 r) 3) (QRChain.legB 11 (md 11 r))))

set_option maxRecDepth 100000 in
theorem chkQ_true : chkQ = true := by decide

theorem sq_neg22 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 11) (hc : chi88 (k m + 1) = 1) :
    ∃ x : Nat, IDv ((k m + 1 : Nat) : Int) ((x : Int) * x + 22) := by
  have hl := LibLegMul.legB_mul m hp (LibRoot24.mk_m2_ne' m hp) (mk11_ne m hne)
  rw [LibRoot24.legB_m2 m hp, legB_11 m hp hne, LibRoot15.md_of_md_mul 8 11 (k m + 1) (by decide),
    LibRoot15.md_of_md_mul 4 22 (k m + 1) (by decide), LibRoot15.md_of_md_mul 11 8 (k m + 1) (by decide)] at hl
  have t := allB_spec _ _ chkQ_true (md 88 (k m + 1)) (md_lt (by decide) _)
  have hi : ieq (LibTheta24D.F8 (md 8 (md 88 (k m + 1))) * LibChi11.F11 (md 11 (md 88 (k m + 1)))) 1 = true := by
    have : LibTheta24D.F8 (md 8 (md 88 (k m + 1))) * LibChi11.F11 (md 11 (md 88 (k m + 1))) = 1 := by
      rw [← LibRoot15.md_of_md_mul 8 11 (k m + 1) (by decide), ← LibRoot15.md_of_md_mul 11 8 (k m + 1) (by decide)]; exact hc
    rw [this]; exact ieq_self 1
  have hodd : Nat.beq (md 2 (md 88 (k m + 1))) 0 = false := by
    rw [← LibRoot15.md_of_md_mul 2 44 (k m + 1) (by decide)]
    have e : md 2 (k m + 1) = 1 := (md_unique (by decide) (show k m + 1 = 2 * (m + 1) + 1 from rfl)).1
    rw [e]; rfl
  rw [hi, hodd] at t
  have ht : QRChain.legB (k m + 1) (k m * 2 * 11) = true := by
    rw [hl]; exact t
  obtain ⟨x, hx⟩ := (QRChain.legB_iff (k m) (k m * 2 * 11)).1 ht
  rw [LibFTAB.rem_eq_md, LibFTAB.rem_eq_md] at hx
  obtain ⟨c, hc'⟩ := LibThue.idv_of_md hx
  refine ⟨x, c + 22, ?_⟩
  have e1 : ((k m * 2 * 11 : Nat) : Int) = ((k m : Nat) : Int) * 22 := by
    show ((k m : Nat) : Int) * 2 * 11 = _; lib_int
  have e2 : ((k m + 1 : Nat) : Int) = ((k m : Nat) : Int) + 1 := rfl
  have e3 : ((x * x : Nat) : Int) = (x : Int) * x := rfl
  rw [e1, e3] at hc'
  rw [e2] at hc' ⊢
  have : (x : Int) * x = ((k m : Nat) : Int) * 22 + (((k m : Nat) : Int) + 1) * c := by
    rw [← hc']; lib_int
  rw [this]; lib_int

theorem split88 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi88 p = 1) :
    ∃ u v : Int, gd1 11 u v = (p : Int) ∨ gd2 11 u v = (p : Int) := by
  have h211 := prime_to_22 (n := p) (by rw [hc]; decide)
  obtain ⟨m, hm⟩ := LibTheta11.odd_prime_k hP (LibRoot20.ndvd2 hP h211.1)
  have hp1 : LibZp.Prime1 (LibEulerCrit.k m) := LibPrimeB.prime1_of_prime (hm ▸ hP)
  have hne : k m + 1 ≠ 11 := fun e => h211.2 (by rw [hm, e]; exact ⟨1, rfl⟩)
  obtain ⟨t, ht⟩ := sq_neg22 m hp1 hne (hm ▸ hc)
  rw [← hm] at ht
  exact LibSplit88.rep_of_root88 hP t ht

theorem no_root88 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi88 p = -1) : ∀ t : Int, ¬ IDv (p : Int) (t * t + 22) := by
  intro t ⟨b, hb⟩
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  have h211 := prime_to_22 (n := p) (by rw [hc]; decide)
  obtain ⟨tn, a, ha⟩ := res_nat hp0 t
  have ht : IDv (p : Int) ((tn : Int) * tn + 22) := ⟨b + a * ((tn : Int) + t), by
    have e : (tn : Int) * tn + 22 = (t * t + 22) + ((tn : Int) - t) * ((tn : Int) + t) := by lib_int
    rw [e, hb, ha]; lib_int⟩
  have hv : chi88 p = 1 := by
    obtain ⟨u, v, h | h⟩ := LibSplit88.rep_of_root88 hP tn ht
    · obtain ⟨e1, e2⟩ := gen1 h h211.1 h211.2
      unfold chi88; rw [e1, e2]; rfl
    · obtain ⟨e1, e2⟩ := gen2 h h211.1 h211.2
      unfold chi88; rw [e1, e2]; rfl
  rw [hv] at hc; exact absurd hc (by decide)

theorem inert88_g1 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi88 p = -1) :
    ∀ x y : Int, IDv (p : Int) (gd1 11 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases (show IDv (p : Int) y ∨ ¬ IDv (p : Int) y from by
    cases e : dB p y
    · exact Or.inr (fun h => by rw [dB_of hp0 h] at e; exact Bool.noConfusion e)
    · exact Or.inl (dB_true e)) with
  | inl hy =>
    have hx2 : IDv (p : Int) (x * x) := LibNormPiC.idv_eq (idv_lin hN hy 1 (-(22 * y)))
      (by unfold gd1; lib_int)
    exact ⟨(euclid_int hP.2 hx2).elim id id, hy⟩
  | inr hy =>
    exfalso
    obtain ⟨w, hw⟩ := inv_mod hP.2 hy
    exact no_root88 hP hc (w * x) (LibNormPiC.idv_eq (idv_lin (LibNormPiC.idv_mul_l (w * w) hN) hw 1 (-(22 * (1 + w * y))))
      (by unfold gd1; lib_int))

theorem inert88_g2 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi88 p = -1) :
    ∀ x y : Int, IDv (p : Int) (gd2 11 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have h211 := prime_to_22 (n := p) (by rw [hc]; decide)
  have h1 : IDv (p : Int) (gd1 11 (2 * x) y) := LibNormPiC.idv_eq (LibNormPiC.idv_mul_l 2 hN) (by unfold gd1 gd2; lib_int)
  obtain ⟨h2x, hy⟩ := inert88_g1 hP hc _ _ h1
  cases euclid_int hP.2 (show IDv (p : Int) (2 * x) from h2x) with
  | inl h => exact absurd (idv_natAbs h) (LibRoot20.ndvd2 hP h211.1)
  | inr h => exact ⟨h, hy⟩

end LibRoot88

#print axioms LibRoot88.chi88_cmult
#print axioms LibRoot88.gen1
#print axioms LibRoot88.gen2
#print axioms LibRoot88.prime_to_22
#print axioms LibRoot88.legB_11
#print axioms LibRoot88.sq_neg22
#print axioms LibRoot88.split88
#print axioms LibRoot88.no_root88
#print axioms LibRoot88.inert88_g1
#print axioms LibRoot88.inert88_g2

#print axioms LibRoot88.gen_modD
#print axioms LibRoot88.cast_g2N
#print axioms LibRoot88.sh1
#print axioms LibRoot88.sh2
#print axioms LibRoot88.t18_true
#print axioms LibRoot88.t111_true
#print axioms LibRoot88.t28_true
#print axioms LibRoot88.t211_true
#print axioms LibRoot88.md2_8
#print axioms LibRoot88.md11_11
#print axioms LibRoot88.chkZ8_true
#print axioms LibRoot88.P11
#print axioms LibRoot88.leg11_md
#print axioms LibRoot88.par5
#print axioms LibRoot88.mk11_ne
#print axioms LibRoot88.chkQ_true
