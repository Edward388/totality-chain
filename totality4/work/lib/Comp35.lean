/-
  lib/Comp35.lean — T46 shared library (G1563b, discriminant −35): genus tables and the character χ₋₃₅ for f₁ = x² + xy + 9y², f₂ = 3x² + xy + 3y² (LibSplit35).

    gen_mod        a residue table mod N for a form G gives the value T(p mod N) on every represented p prime to N
    gen1, gen2     f₁(x, y) = p (5, 7 ∤ p) ⇒ χ₋₇(p) = χ₅(p) = 1;  f₂(x, y) = p ⇒ χ₋₇(p) = χ₅(p) = −1  (tables mod 7 and mod 5)
    chi35          χ₋₃₅ (table mod 35) = χ₋₇·χ₅, hence completely multiplicative
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split35
import lib.Root15
import lib.Split7
import lib.Theta20D

namespace LibComp35
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibChi11 LibPairSymA LibSplit35 LibEulerCrit LibZp LibRing

def F35 : Nat → Int
  | 0 => 0 | 1 => 1 | 2 => -1 | 3 => 1 | 4 => 1 | 5 => 0 | 6 => -1 | 7 => 0 | 8 => -1 | 9 => 1
  | 10 => 0 | 11 => 1 | 12 => 1 | 13 => 1 | 14 => 0 | 15 => 0 | 16 => 1 | 17 => 1 | 18 => -1 | 19 => -1
  | 20 => 0 | 21 => 0 | 22 => -1 | 23 => -1 | 24 => -1 | 25 => 0 | 26 => -1 | 27 => 1 | 28 => 0 | 29 => 1
  | 30 => 0 | 31 => -1 | 32 => -1 | 33 => 1 | 34 => -1
  | _ + 35 => 0

def chi35 (n : Nat) : Int := F35 (md 35 n)

def chkProd : Bool := allB 35 (fun r => ieq (F35 r) (LibSplit7.F7 (md 7 r) * LibTheta20D.F5 (md 5 r)))
def chkZ : Bool := allB 35 (fun r => !(Nat.beq (md 5 r) 0 || Nat.beq (md 7 r) 0) || ieq (F35 r) 0)

set_option maxRecDepth 100000 in
theorem chkProd_true : chkProd = true := by decide
set_option maxRecDepth 100000 in
theorem chkZ_true : chkZ = true := by decide

theorem md5_of_md35 (p : Nat) : md 5 p = md 5 (md 35 p) := LibRoot15.md_of_md_mul 5 7 p (by decide)
theorem md7_of_md35 (p : Nat) : md 7 p = md 7 (md 35 p) := LibRoot15.md_of_md_mul 7 5 p (by decide)

theorem chi35_eq (p : Nat) : chi35 p = LibSplit7.chi7 p * LibTheta20D.chi5 p := by
  unfold LibSplit7.chi7 LibTheta20D.chi5
  rw [md7_of_md35, md5_of_md35]
  exact eq_of_ieq (allB_spec _ _ chkProd_true (md 35 p) (md_lt (by decide) p))

theorem chi35_cmult : LibDirTwist.CMult LibInt.intR chi35 := ⟨rfl, fun x y => by
  have a : LibSplit7.chi7 (x * y) = LibSplit7.chi7 x * LibSplit7.chi7 y := LibSplit7.chi7_cmult.2 x y
  have b : LibTheta20D.chi5 (x * y) = LibTheta20D.chi5 x * LibTheta20D.chi5 y := LibTheta20D.chi5_cmult.2 x y
  show chi35 (x * y) = chi35 x * chi35 y
  rw [chi35_eq, chi35_eq x, chi35_eq y, a, b]; lib_int⟩

theorem resN {N : Nat} (hN : 0 < N) (x : Int) : ∃ r : Nat, ∃ A : Int, r < N ∧ x = (r : Int) + (N : Int) * A := by
  obtain ⟨xn, c, hc⟩ := res_nat hN x
  have s := spec N xn
  have hr := md_lt hN xn
  refine ⟨md N xn, (dv N xn : Int) - c, hr, ?_⟩
  have e : (xn : Int) = (N : Int) * (dv N xn : Int) + (md N xn : Int) := congrArg (fun n : Nat => (n : Int)) s
  have hc' : (xn : Int) - x = (N : Int) * c := hc
  have hx : x = (xn : Int) - (N : Int) * c := by rw [← hc']; lib_int
  rw [hx, e]; lib_int

/-- A residue table mod N for a form gives the genus value on represented p prime to N. -/
theorem gen_mod (N : Nat) (hN : 0 < N) (T : Nat → Int) (c : Int) (g : Nat → Nat → Nat) (G : Int → Int → Int)
    (hcast : ∀ r s : Nat, ((g r s : Nat) : Int) = G r s)
    (hsh : ∀ (r s A B : Int), IDv (N : Int) (G (r + (N : Int) * A) (s + (N : Int) * B) - G r s))
    (tab : allB N (fun a => allB N (fun b => Nat.beq (md N (g a b)) 0 || ieq (T (md N (g a b))) c)) = true)
    {x y : Int} {p : Nat} (h : G x y = (p : Int)) (hp : ¬ N ∣ p) : T (md N p) = c := by
  obtain ⟨r, A, hr, hx⟩ := resN hN x
  obtain ⟨s, B, hs, hy⟩ := resN hN y
  have hd : IDv (N : Int) ((p : Int) - ((g r s : Nat) : Int)) := by
    rw [hcast, ← h, hx, hy]; exact hsh r s A B
  have e := LibChi11.md_eq_of_idv hN hd
  have t : (Nat.beq (md N (g r s)) 0 || ieq (T (md N (g r s))) c) = true := allB_spec _ _ (allB_spec _ _ tab r hr) s hs
  rcases LibGenus20.or2' t with h' | h'
  · exact absurd (dvd_of_md_zero (by rw [e]; exact Nat.eq_of_beq_eq_true h')) hp
  · rw [e]; exact eq_of_ieq h'

def g1N (a b : Nat) : Nat := a * a + a * b + 9 * (b * b)
def g2N (a b : Nat) : Nat := 3 * (a * a) + a * b + 3 * (b * b)

def t17 : Bool := allB 7 (fun a => allB 7 (fun b => Nat.beq (md 7 (g1N a b)) 0 || ieq (LibSplit7.F7 (md 7 (g1N a b))) 1))
def t15 : Bool := allB 5 (fun a => allB 5 (fun b => Nat.beq (md 5 (g1N a b)) 0 || ieq (LibTheta20D.F5 (md 5 (g1N a b))) 1))
def t27 : Bool := allB 7 (fun a => allB 7 (fun b => Nat.beq (md 7 (g2N a b)) 0 || ieq (LibSplit7.F7 (md 7 (g2N a b))) (-1)))
def t25 : Bool := allB 5 (fun a => allB 5 (fun b => Nat.beq (md 5 (g2N a b)) 0 || ieq (LibTheta20D.F5 (md 5 (g2N a b))) (-1)))

set_option maxRecDepth 100000 in
theorem t17_true : t17 = true := by decide
set_option maxRecDepth 100000 in
theorem t15_true : t15 = true := by decide
set_option maxRecDepth 100000 in
theorem t27_true : t27 = true := by decide
set_option maxRecDepth 100000 in
theorem t25_true : t25 = true := by decide

theorem cast1 (r s : Nat) : ((g1N r s : Nat) : Int) = f1q (Qc 2) r s := by
  show (r : Int) * r + (r : Int) * s + 9 * ((s : Int) * s) = _; unfold f1q; rw [Q3]; lib_int
theorem cast2 (r s : Nat) : ((g2N r s : Nat) : Int) = f2q (Qc 2) r s := by
  show 3 * ((r : Int) * r) + (r : Int) * s + 3 * ((s : Int) * s) = _; unfold f2q; rw [Q3]

theorem sh1 (T : Nat) (r s A B : Int) : IDv (T : Int) (f1q (Qc 2) (r + (T : Int) * A) (s + (T : Int) * B) - f1q (Qc 2) r s) :=
  ⟨2 * (r * A) + (T : Int) * (A * A) + r * B + s * A + (T : Int) * (A * B) + 9 * (2 * (s * B) + (T : Int) * (B * B)),
    by unfold f1q; rw [Q3]; lib_int⟩
theorem sh2 (T : Nat) (r s A B : Int) : IDv (T : Int) (f2q (Qc 2) (r + (T : Int) * A) (s + (T : Int) * B) - f2q (Qc 2) r s) :=
  ⟨3 * (2 * (r * A) + (T : Int) * (A * A)) + r * B + s * A + (T : Int) * (A * B) + 3 * (2 * (s * B) + (T : Int) * (B * B)),
    by unfold f2q; rw [Q3]; lib_int⟩

theorem gen1 {x y : Int} {p : Nat} (h : f1q (Qc 2) x y = (p : Int)) (h5 : ¬ 5 ∣ p) (h7 : ¬ 7 ∣ p) :
    LibSplit7.chi7 p = 1 ∧ LibTheta20D.chi5 p = 1 :=
  ⟨gen_mod 7 (by decide) LibSplit7.F7 1 g1N (f1q (Qc 2)) cast1 (sh1 7) t17_true h h7,
   gen_mod 5 (by decide) LibTheta20D.F5 1 g1N (f1q (Qc 2)) cast1 (sh1 5) t15_true h h5⟩

theorem gen2 {x y : Int} {p : Nat} (h : f2q (Qc 2) x y = (p : Int)) (h5 : ¬ 5 ∣ p) (h7 : ¬ 7 ∣ p) :
    LibSplit7.chi7 p = -1 ∧ LibTheta20D.chi5 p = -1 :=
  ⟨gen_mod 7 (by decide) LibSplit7.F7 (-1) g2N (f2q (Qc 2)) cast2 (sh2 7) t27_true h h7,
   gen_mod 5 (by decide) LibTheta20D.F5 (-1) g2N (f2q (Qc 2)) cast2 (sh2 5) t25_true h h5⟩

theorem prime_to_35 {n : Nat} (hc : chi35 n ≠ 0) : ¬ 5 ∣ n ∧ ¬ 7 ∣ n := by
  have t := allB_spec _ _ chkZ_true (md 35 n) (md_lt (by decide) n)
  rcases LibRoot20.or2 t with h | h
  · have h' := LibRoot20.not_true h
    constructor
    · intro hd
      have e : md 5 (md 35 n) = 0 := by rw [← md5_of_md35]; exact md_zero_of_dvd (by decide) hd
      rw [e] at h'; exact Bool.noConfusion h'
    · intro hd
      have e : md 7 (md 35 n) = 0 := by rw [← md7_of_md35]; exact md_zero_of_dvd (by decide) hd
      rw [e] at h'
      cases hb : Nat.beq (md 5 (md 35 n)) 0 <;> rw [hb] at h' <;> exact Bool.noConfusion h'
  · exact absurd (LibTheta11.ieq_eq h) hc

end LibComp35

#print axioms LibComp35.chi35_eq
#print axioms LibComp35.chi35_cmult
#print axioms LibComp35.gen_mod
#print axioms LibComp35.gen1
#print axioms LibComp35.gen2
#print axioms LibComp35.prime_to_35

#print axioms LibComp35.chkProd_true
#print axioms LibComp35.chkZ_true
#print axioms LibComp35.md5_of_md35
#print axioms LibComp35.md7_of_md35
#print axioms LibComp35.resN
#print axioms LibComp35.t17_true
#print axioms LibComp35.t15_true
#print axioms LibComp35.t27_true
#print axioms LibComp35.t25_true
#print axioms LibComp35.cast1
#print axioms LibComp35.cast2
#print axioms LibComp35.sh1
#print axioms LibComp35.sh2
