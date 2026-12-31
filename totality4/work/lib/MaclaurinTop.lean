/-
  lib/MaclaurinTop.lean — T46 shared library (G1072): AM–GM for the products u_i = Π_{j≠i} x_j.

    prod_smul       Π (x·l) = x^{|l|} Π l
    prod_uu         Π uu (x :: l) = e_{n}^{|l|}          (n = |l| + 1, e_n = pr)
    uu_nonneg       entries ≥ 0 ⇒ entries of uu ≥ 0
    mac_top         entries ≥ 0, n = m + 1 ⇒ n^n e_n^m ≤ e_{n−1}^n      (Maclaurin at the top degree)
  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AmGmN
import lib.NewtonLast

namespace LibMaclaurinTop
open DetChain LibRing YMChain LibPascalLC LibChebPow LibNewtonK1 LibNewtonLast LibAmGmN

variable {R : Type} (K : CRing R)

theorem prod_smul (x : R) : ∀ l : List R, prodL K (smul K x l) = K.mul (pw K x l.length) (prodL K l)
  | [] => by show K.one = K.mul K.one K.one; lib_ring
  | y :: l => by
    show K.mul (K.mul x y) (prodL K (smul K x l)) = K.mul (K.mul (pw K x l.length) x) (K.mul y (prodL K l))
    rw [prod_smul x l]; lib_ring

theorem prod_uu : ∀ (x : R) (l : List R), prodL K (uu K (x :: l)) = pw K (pr K (x :: l)) l.length
  | x, [] => by show K.mul K.one K.one = K.one; lib_ring
  | x, y :: l => by
    show K.mul (pr K (y :: l)) (prodL K (smul K x (uu K (y :: l)))) = K.mul (pw K (K.mul x (pr K (y :: l))) l.length) (K.mul x (pr K (y :: l)))
    rw [prod_smul, prod_uu y l, len_uu, LibAmGmN.pw_mul]
    show K.mul (pr K (y :: l)) (K.mul (K.mul (pw K x l.length) x) (pw K (pr K (y :: l)) l.length))
      = K.mul (K.mul (pw K x l.length) (pw K (pr K (y :: l)) l.length)) (K.mul x (pr K (y :: l)))
    lib_ring

variable (O : ORing K)

theorem pr_nonneg : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (pr K l)
  | [], _ => LibLCHeat.zero_le_one K O
  | x :: l, h => O.mul_nonneg _ _ (h x (List.Mem.head _)) (pr_nonneg l (fun z hz => h z (List.Mem.tail _ hz)))

theorem smul_nonneg (x : R) (hx : O.le K.zero x) : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → ∀ z, z ∈ smul K x l → O.le K.zero z
  | [], _, _, hz => nomatch hz
  | y :: l, h, _, List.Mem.head _ => O.mul_nonneg _ _ hx (h y (List.Mem.head _))
  | _ :: l, h, z, List.Mem.tail _ hz => smul_nonneg x hx l (fun w hw => h w (List.Mem.tail _ hw)) z hz

theorem uu_nonneg : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → ∀ z, z ∈ uu K l → O.le K.zero z
  | [], _, _, hz => nomatch hz
  | x :: l, h, _, List.Mem.head _ => pr_nonneg K O l (fun w hw => h w (List.Mem.tail _ hw))
  | x :: l, h, z, List.Mem.tail _ hz =>
    smul_nonneg K O x (h x (List.Mem.head _)) (uu K l) (uu_nonneg l (fun w hw => h w (List.Mem.tail _ hw))) z hz

/-- **Maclaurin at the top degree**: n^n e_n^{n−1} ≤ e_{n−1}^n for nonnegative entries. -/
theorem mac_top (h10 : K.one ≠ K.zero) (x : R) (l : List R) (h : ∀ y, y ∈ x :: l → O.le K.zero y) :
    O.le (K.mul (pw K (castN K (l.length + 1)) (l.length + 1)) (pw K (pr K (x :: l)) l.length))
      (pw K (ef K (x :: l)) (l.length + 1)) := by
  have a := amgm_n K O h10 (uu K (x :: l)) (uu_nonneg K O (x :: l) h)
  rw [prod_uu, s1_uu, len_uu] at a
  exact a

end LibMaclaurinTop

#print axioms LibMaclaurinTop.prod_uu
#print axioms LibMaclaurinTop.mac_top

#print axioms LibMaclaurinTop.prod_smul
#print axioms LibMaclaurinTop.pr_nonneg
#print axioms LibMaclaurinTop.smul_nonneg
#print axioms LibMaclaurinTop.uu_nonneg
