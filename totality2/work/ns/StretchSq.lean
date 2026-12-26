/-
  ns/StretchSq.lean — T37 goal G795cnB2-S3 (the stretching cell StretchHalf in square form): the open cell
  ns/EnstStep3.StretchHalf c (for good states of enstrophy at most c nu^2 the stretching term is at most half the
  dissipation, 2T <= nu P) follows from the square-root-free cubic bound
      TriadSq S :  T^2 <= S E P^2   for every good state,
  where T = sum |k|^2 m_k . N(m)_k, E the enstrophy and P = sum |k|^4 |m_k|^2, as soon as 4 S c <= 1.
  (By weighted Cauchy-Schwarz TriadSq holds with S the lattice sum of |p|^(-4) over p /= 0, which is the next cell.)
    Tst, Pst       the stretching term and the dissipation sum
    TriadSq S      the open cubic bound
    nn_of_le       Le x y gives y - x >= 0
    half_of_sq     4 T^2 <= 4 S E P^2 <= nu^2 P^2 gives 2T <= nu P (square root free, via ns/SqRoot)
    stretch_of_sq  TriadSq S and 4 S c <= 1 give StretchHalf c
  Lean 4 core plus ns/EnstStep3, ns/SqRoot, ns/CNEnergyStep. Proofs by hand.
-/
import ns.EnstStep3
import ns.SqRoot
import ns.CNEnergyStep
import ns.CNRunE

namespace StretchSq
open LibRat LibRing GalerkinQ GalerkinCN FlatV Open.NS NSChain DyadicSmallGlobal

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The stretching term sum over the box of |k|^2 m_k . N(m)_k. -/
def Tst (R : Nat) (m : K3 → V) : Q := lsumK (fun k => M (k2 k) (vdot (m k) (nonlin R m k))) (box R)

/-- The dissipation sum over the box of |k|^4 |m_k|^2. -/
def Pst (R : Nat) (m : K3 → V) : Q := lsumK (fun k => M (M (k2 k) (k2 k)) (vnorm2 (m k))) (box R)

/-- The open cubic bound T^2 <= S E P^2 for every good state. -/
def TriadSq (S : Q) : Prop :=
  ∀ (R : Nat) (m : K3 → V), GoodState R m →
    ratPos.nn (A (M S (M (enstrophy R m) (M (Pst R m) (Pst R m)))) (N (M (Tst R m) (Tst R m))))

theorem nn_of_le (x y : Q) (h : Le ratR RatModel.ratOrd.toCone x y) : ratPos.nn (A y (N x)) := by
  obtain ⟨d, hd, e⟩ := h
  rw [← e]
  exact PpLip.nn_eq (by lib_ring) hd

/-- Four copies. -/
def X4 (x : Q) : Q := A (A x x) (A x x)

theorem nn4 (x : Q) (h : ratPos.nn x) : ratPos.nn (X4 x) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ h h) (ratPos.nn_add _ _ h h)

/-- **4 T^2 <= 4 S E P^2 <= nu^2 P^2 gives 2T <= nu P.** -/
theorem half_of_sq (T P ν S E c : Q) (hν : ratPos.nn ν) (hP : ratPos.nn P) (hS : ratPos.nn S)
    (hE : ratPos.nn (A (M c (M ν ν)) (N E))) (h4 : ratPos.nn (A ratR.one (N (X4 (M S c)))))
    (hT : ratPos.nn (A (M S (M E (M P P))) (N (M T T)))) :
    ratPos.nn (A (M ν P) (N (A T T))) := by
  have hνP : ratPos.nn (M ν P) := ratPos.nn_mul _ _ hν hP
  have hP2 : ratPos.nn (M P P) := ratPos.nn_mul _ _ hP hP
  have sq : ratPos.nn (A (M (M ν P) (M ν P)) (N (M (A T T) (A T T)))) := by
    have e : A (M (M ν P) (M ν P)) (N (M (A T T) (A T T)))
        = A (M (A ratR.one (N (X4 (M S c)))) (M (M ν P) (M ν P)))
          (A (X4 (M (M S (M P P)) (A (M c (M ν ν)) (N E)))) (X4 (A (M S (M E (M P P))) (N (M T T))))) := by
      unfold X4
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ h4 (ratPos.nn_mul _ _ hνP hνP))
      (ratPos.nn_add _ _ (nn4 _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hS hP2) hE)) (nn4 _ hT))
  exact nn_of_le _ _ (SqRoot.le_of_sq_le ratR RatModel.ratOrd (A T T) (M ν P) hνP (CNEnergyStep.le_of _ _ sq))

theorem pst_nn (R : Nat) (m : K3 → V) : ratPos.nn (Pst R m) :=
  CNEnergyBox.lsum_nn _ (fun k => ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (CNEnergyBox.k2_nn k) (CNEnergyBox.k2_nn k))
    (CNEnergyQ.vn_nn _)) (box R)

/-- **TriadSq S and 4 S c <= 1 give StretchHalf c.** -/
theorem stretch_of_sq (S c : Q) (hS : ratPos.nn S) (h4 : ratPos.nn (A ratR.one (N (X4 (M S c)))))
    (hT : TriadSq S) : EnstStep3.StretchHalf c := by
  intro R ν m hν hg hE
  rw [CNZero.two_eq]
  have r := half_of_sq (Tst R m) (Pst R m) ν S (enstrophy R m) c (CNRunE.nn_of_pos ν hν) (pst_nn R m) hS
    (QLe.nn_sub_of_le hE) h4 (hT R m hg)
  exact PpLip.nn_eq (by unfold Tst Pst; lib_ring) r

end StretchSq

#print axioms StretchSq.Tst
#print axioms StretchSq.Pst
#print axioms StretchSq.TriadSq
#print axioms StretchSq.nn_of_le
#print axioms StretchSq.X4
#print axioms StretchSq.nn4
#print axioms StretchSq.half_of_sq
#print axioms StretchSq.pst_nn
#print axioms StretchSq.stretch_of_sq
