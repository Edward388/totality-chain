/-
  lib/NormPiA.lean — T46 shared library (G1518, theta series of x² + xy + c·y²): integer helpers.

    natAbs_negOfNat, natAbs_mul      |−k| = k,  |ab| = |a||b|
    sq_natAbs                        x·x = |x|·|x|  (as Int)
    idv_natAbs, natAbs_idv           (p : Int) ∣ z  ⇔  p ∣ |z|
    euclid_int                       p prime, p ∣ ab ⇒ p ∣ a ∨ p ∣ b   (Int)
    dvI, dvI_mul, idv_dvI            division by p on Int:  dvI p (p·k) = k
    dB, dB_true, dB_of               Boolean test for p ∣ z
    cancel_int                       p ≠ 0, p·x = p·x' ⇒ x = x'
    Nf, Nf_bound                     Nf c x y = x² + xy + c·y²;  Nf (c'+1) x y = n ⇒ |x|, |y| ≤ 4(c'+1)n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IntBox

namespace LibNormPiA
open LibMod LibGcd

theorem natAbs_negOfNat : ∀ k : Nat, (Int.negOfNat k).natAbs = k
  | 0 => rfl
  | _ + 1 => rfl

theorem natAbs_mul : ∀ a b : Int, (a * b).natAbs = a.natAbs * b.natAbs
  | Int.ofNat _, Int.ofNat _ => rfl
  | Int.ofNat m, Int.negSucc n => natAbs_negOfNat (m * (n + 1))
  | Int.negSucc m, Int.ofNat n => natAbs_negOfNat ((m + 1) * n)
  | Int.negSucc _, Int.negSucc _ => rfl

theorem sq_natAbs : ∀ x : Int, x * x = ((x.natAbs * x.natAbs : Nat) : Int)
  | Int.ofNat _ => rfl
  | Int.negSucc _ => rfl

theorem idv_natAbs {p : Nat} {z : Int} (h : IDv (p : Int) z) : p ∣ z.natAbs := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k.natAbs, by rw [hk, natAbs_mul]; rfl⟩

theorem natAbs_idv {p : Nat} : ∀ {z : Int}, p ∣ z.natAbs → IDv (p : Int) z
  | Int.ofNat m, ⟨k, hk⟩ => ⟨(k : Int), by show ((m : Nat) : Int) = _; rw [show m = p * k from hk]; rfl⟩
  | Int.negSucc m, ⟨k, hk⟩ => ⟨-(k : Int), by
      have hk' : m + 1 = p * k := hk
      show Int.negSucc m = (p : Int) * -(k : Int)
      rw [← LibIntBox.negSucc_eq]
      have e : ((m + 1 : Nat) : Int) = ((p * k : Nat) : Int) := congrArg _ hk'
      have e2 : (m : Int) + 1 = (p : Int) * (k : Int) := e
      rw [e2]; lib_int⟩

theorem euclid_int {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) {a b : Int} (h : IDv (p : Int) (a * b)) :
    IDv (p : Int) a ∨ IDv (p : Int) b := by
  have h' := idv_natAbs h
  rw [natAbs_mul] at h'
  cases euclid_prime hP h' with
  | inl h1 => exact Or.inl (natAbs_idv h1)
  | inr h2 => exact Or.inr (natAbs_idv h2)

def dvI (p : Nat) : Int → Int
  | Int.ofNat m => Int.ofNat (dv p m)
  | Int.negSucc m => -(Int.ofNat (dv p (m + 1)))

theorem dvI_mul {p : Nat} (hp : 0 < p) : ∀ k : Int, dvI p ((p : Int) * k) = k
  | Int.ofNat t => by
    show Int.ofNat (dv p (p * t)) = Int.ofNat t
    rw [LibTwoSqPi.dv_mul hp]
  | Int.negSucc t => by
    obtain ⟨q, hq⟩ := LibHeckeRel.ex_add hp
    have e : p * (t + 1) = (q * (t + 1) + t) + 1 := by rw [hq]; lib_nat
    show dvI p (Int.negOfNat (p * (t + 1))) = Int.negSucc t
    rw [e]
    show -(Int.ofNat (dv p (q * (t + 1) + t + 1))) = Int.negSucc t
    rw [← e, LibTwoSqPi.dv_mul hp]
    rfl

theorem idv_dvI {p : Nat} (hp : 0 < p) {z : Int} (h : IDv (p : Int) z) : z = (p : Int) * dvI p z := by
  obtain ⟨k, hk⟩ := h
  rw [hk, dvI_mul hp]

def dB (p : Nat) (z : Int) : Bool := Nat.beq (md p z.natAbs) 0

theorem dB_true {p : Nat} {z : Int} (h : dB p z = true) : IDv (p : Int) z :=
  natAbs_idv (dvd_of_md_zero (Nat.eq_of_beq_eq_true h))

theorem dB_of {p : Nat} (hp : 0 < p) {z : Int} (h : IDv (p : Int) z) : dB p z = true := by
  unfold dB; rw [md_zero_of_dvd hp (idv_natAbs h)]; rfl

theorem cancel_int {p : Int} (hp : p ≠ 0) {x x' : Int} (h : p * x = p * x') : x = x' :=
  DetChain.inj1' LibInt.intR LibInt.int_noZD p x x' hp h

theorem natCast_ne {p : Nat} (hp : 0 < p) : (p : Int) ≠ 0 := by
  cases p with
  | zero => exact absurd hp (Nat.lt_irrefl 0)
  | succ q => exact fun h => Int.noConfusion h (fun h' => Nat.noConfusion h')

def Nf (c : Nat) (x y : Int) : Int := x * x + x * y + (c : Int) * (y * y)

theorem le_sq' (a : Nat) : a ≤ a * a := LibTwoSqP2.le_sq a

theorem Nf_bound (c' n : Nat) (x y : Int) (h : Nf (c' + 1) x y = (n : Int)) :
    x.natAbs ≤ 4 * (c' + 1) * n ∧ y.natAbs ≤ 4 * (c' + 1) * n := by
  have i1 : ((4 * (c' + 1) * n : Nat) : Int)
      = (((x + 2 * (c' + 1 : Nat) * y).natAbs * (x + 2 * (c' + 1 : Nat) * y).natAbs + (4 * c' + 3) * (x.natAbs * x.natAbs) : Nat) : Int) := by
    show (4 : Int) * ((c' : Int) + 1) * (n : Int)
      = (((x + 2 * (c' + 1 : Nat) * y).natAbs * (x + 2 * (c' + 1 : Nat) * y).natAbs : Nat) : Int)
        + (4 * (c' : Int) + 3) * ((x.natAbs * x.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← h]
    unfold Nf; show _ = (x + 2 * ((c' : Int) + 1) * y) * (x + 2 * ((c' : Int) + 1) * y) + _
    show 4 * ((c' : Int) + 1) * (x * x + x * y + ((c' : Int) + 1) * (y * y)) = _
    lib_int
  have i2 : ((4 * n : Nat) : Int)
      = (((2 * x + y).natAbs * (2 * x + y).natAbs + (4 * c' + 3) * (y.natAbs * y.natAbs) : Nat) : Int) := by
    show (4 : Int) * (n : Int)
      = (((2 * x + y).natAbs * (2 * x + y).natAbs : Nat) : Int) + (4 * (c' : Int) + 3) * ((y.natAbs * y.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← h]
    unfold Nf; show 4 * (x * x + x * y + ((c' : Int) + 1) * (y * y)) = _ + (4 * (c' : Int) + 3) * (y * y)
    lib_int
  have n1 := Int.ofNat.inj i1
  have n2 := Int.ofNat.inj i2
  have key : ∀ a e : Nat, ∀ m : Nat, m = e + (4 * c' + 3) * (a * a) → a ≤ m := fun a e m hm => by
    rw [hm]
    exact Nat.le_trans (le_sq' a) (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)) (Nat.le_add_left _ _))
  exact ⟨key _ _ _ n1, Nat.le_trans (key _ _ _ n2)
    (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 4 (Nat.succ_le_succ (Nat.zero_le c'))))⟩

end LibNormPiA

#print axioms LibNormPiA.natAbs_negOfNat
#print axioms LibNormPiA.natAbs_mul
#print axioms LibNormPiA.sq_natAbs
#print axioms LibNormPiA.idv_natAbs
#print axioms LibNormPiA.natAbs_idv
#print axioms LibNormPiA.euclid_int
#print axioms LibNormPiA.dvI_mul
#print axioms LibNormPiA.idv_dvI
#print axioms LibNormPiA.dB_true
#print axioms LibNormPiA.dB_of
#print axioms LibNormPiA.cancel_int
#print axioms LibNormPiA.natCast_ne
#print axioms LibNormPiA.Nf_bound

#print axioms LibNormPiA.le_sq'
