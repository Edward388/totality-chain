/-
  ns/MidOut3.lean — T37 goal G795cnB2-S6e (the far midpoint branch, threshold form, toward MidSmall): for an
  approximate Crank-Nicolson step a -> b (residual sum <= eps) whose midpoint m is a good state, write E_a, E_m for the
  box enstrophies, P = sum |k|^4 |m_k|^2, V = sum |m_k|^2, Z = h^2 nu^2 P, C_L = sum of the low-mode indicator and
  H_L = sum of the tail weight (ns/TriadSplit), and Y = 2 h nu (E_m - E_a) - eps. If Y >= 0 (the midpoint grew) and
  the shell L is high enough, 16 H_L E_m <= nu^2, then
      4 Z (4 h^2 C_L V E_m - Y) >= 0,
  so for P > 0:  2 h nu (E_m - E_a) - eps <= 4 h^2 C_L V E_m. With C_L <= (2L+1)^3 (ns/ChiCount) and
  H_L <= 135/(L+1) (ns/LatTailQ) a midpoint that grows past E_a + eps/(2 h nu) needs nu <= 2 h C_L V roughly, a
  threshold that goes to infinity as h -> 0.
    Ens          the box enstrophy sum
    gen_alg      the arithmetic of one step
    step_gen     one step without the stretching hypothesis: h nu E_b <= h nu E_a + 2 h^2 nu T - h^2 nu^2 P + eps
    conv2        midpoint convexity doubled: E_a + E_b - 2 E_m >= 0
    nn2, nn8     nonnegativity of 2x and 8x
    out_alg      the square-root-free arithmetic
    mid_out3     the statement
  Lean 4 core plus ns/TriadSplit, ns/MidConv, ns/StretchSq. Proofs by hand.
-/
import ns.TriadSplit
import ns.MidConv
import ns.StretchSq
import ns.GoodEnergy

namespace MidOut3
open LibRat LibRing GalerkinQ GalerkinCN FlatV Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "F2" => A ratR.one ratR.one
local notation "F4" => A F2 F2
local notation "F8" => A F4 F4
local notation "F16" => A F8 F8

/-- The box enstrophy sum. -/
def Ens (R : Nat) (u : K3 → V) : Q := lsumK (fun k => M (k2 k) (vnorm2 (u k))) (box R)

/-- **One step without the stretching hypothesis.** -/
theorem gen_alg (Ea Eb P T X Rr eps h ν : Q) (hEb : Eb = CNEnstQ.G4 h Ea T (M ν P) X)
    (rs : ratPos.nn (A (A (M (M (M h ν) (M h ν)) P) Rr) (N (M (M (qI 2) (M h ν)) X))))
    (hr : ratPos.nn (A eps (N Rr))) :
    ratPos.nn (A (A (A (A (M (M h ν) Ea) (M (M F2 (M (M h h) ν)) T)) (N (M (M (M h h) (M ν ν)) P))) eps)
      (N (M (M h ν) Eb))) := by
  rw [hEb]
  unfold CNEnstQ.G4
  have e : A (A (A (A (M (M h ν) Ea) (M (M F2 (M (M h h) ν)) T)) (N (M (M (M h h) (M ν ν)) P))) eps)
      (N (M (M h ν) (A (A (A Ea (M (M (qI 2) h) T)) (N (M (M (qI 2) h) (M ν P)))) (M (qI 2) X))))
      = A (A (A (M (M (M h ν) (M h ν)) P) Rr) (N (M (M (qI 2) (M h ν)) X))) (A eps (N Rr)) := by
    rw [CNZero.two_eq]
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ rs hr

theorem step_gen (R : Nat) (ν h eps : Q) (a b : K3 → V)
    (hr : ratPos.nn (A eps (N (lsumK (fun k => vnorm2 (cnRes R ν h a b k)) (box R))))) :
    ratPos.nn (A (A (A (A (M (M h ν) (Ens R a)) (M (M F2 (M (M h h) ν)) (StretchSq.Tst R (mid a b))))
      (N (M (M (M h h) (M ν ν)) (StretchSq.Pst R (mid a b))))) eps) (N (M (M h ν) (Ens R b)))) := by
  have rs := EnstStep3.resid_sum (M h ν) (mid a b) (cnRes R ν h a b) (box R)
  have e := CNEnstQ.enst_id R ν h a b
  rw [EnstStep3.visc_eq ν (mid a b) (box R)] at e
  exact gen_alg _ _ _ _ _ _ eps h ν e rs hr

/-- **Midpoint convexity, doubled.** -/
theorem conv2 (R : Nat) (a b : K3 → V) :
    ratPos.nn (A (A (Ens R a) (Ens R b)) (N (A (Ens R (mid a b)) (Ens R (mid a b))))) := by
  have mc := MidConv.mid_enst a b (box R)
  revert mc
  show ratPos.nn (A (M halfQ (A (Ens R a) (Ens R b))) (N (Ens R (mid a b)))) → _
  generalize Ens R a = Ea
  generalize Ens R b = Eb
  generalize Ens R (mid a b) = Em
  intro mc
  have e1 : A (A (M halfQ (A Ea Eb)) (N Em)) (A (M halfQ (A Ea Eb)) (N Em))
      = A (M (M (qI 2) halfQ) (A Ea Eb)) (N (A Em Em)) := by
    rw [CNZero.two_eq]
    lib_ring
  have e2 : A (A Ea Eb) (N (A Em Em)) = A (A (M halfQ (A Ea Eb)) (N Em)) (A (M halfQ (A Ea Eb)) (N Em)) := by
    rw [e1, CNZero.two_half]
    lib_ring
  rw [e2]
  exact ratPos.nn_add _ _ mc mc

theorem nn2 (x : Q) (h : ratPos.nn x) : ratPos.nn (M F2 x) := by
  have e : M F2 x = A x x := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ h h

theorem nn8 (x : Q) (h : ratPos.nn x) : ratPos.nn (M F8 x) := by
  have e : M F8 x = M F2 (M F2 (M F2 x)) := by lib_ring
  rw [e]
  exact nn2 _ (nn2 _ (nn2 _ h))

/-- **The square-root-free arithmetic.** With S = 2 h^2 nu T - Y - Z >= 0, Y >= 0, Z = h^2 nu^2 P >= 0, the triad bound
T^2 <= 2 C P V E + 2 H P^2 E and 16 H E <= nu^2:  4 Z (4 h^2 C V E - Y) >= 0. -/
theorem out_alg (Ea Eb Em T P C V H eps h ν : Q) (hν : ratPos.nn ν) (hh : ratPos.nn h) (hP : ratPos.nn P)
    (g : ratPos.nn (A (A (A (A (M (M h ν) Ea) (M (M F2 (M (M h h) ν)) T)) (N (M (M (M h h) (M ν ν)) P))) eps)
      (N (M (M h ν) Eb))))
    (c2 : ratPos.nn (A (A Ea Eb) (N (A Em Em))))
    (hY : ratPos.nn (A (M (M F2 (M h ν)) (A Em (N Ea))) (N eps)))
    (ts : ratPos.nn (A (A (M F2 (M (M C P) (M V Em))) (M F2 (M (M H P) (M P Em)))) (N (M T T))))
    (hH : ratPos.nn (A (M ν ν) (N (M F16 (M H Em))))) :
    ratPos.nn (M (M F4 (M (M (M h h) (M ν ν)) P))
      (A (M (M F4 (M h h)) (M C (M V Em))) (N (A (M (M F2 (M h ν)) (A Em (N Ea))) (N eps))))) := by
  have hhν : ratPos.nn (M h ν) := ratPos.nn_mul _ _ hh hν
  -- S = g + h nu (Ea + Eb - 2 Em)
  have hS : ratPos.nn (A (A (M (M F2 (M (M h h) ν)) T) (N (A (M (M F2 (M h ν)) (A Em (N Ea))) (N eps))))
      (N (M (M (M h h) (M ν ν)) P))) := by
    have e : A (A (M (M F2 (M (M h h) ν)) T) (N (A (M (M F2 (M h ν)) (A Em (N Ea))) (N eps))))
        (N (M (M (M h h) (M ν ν)) P))
        = A (A (A (A (A (M (M h ν) Ea) (M (M F2 (M (M h h) ν)) T)) (N (M (M (M h h) (M ν ν)) P))) eps)
            (N (M (M h ν) Eb))) (M (M h ν) (A (A Ea Eb) (N (A Em Em)))) := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ g (ratPos.nn_mul _ _ hhν c2)
  revert hS
  revert hY
  generalize A (M (M F2 (M h ν)) (A Em (N Ea))) (N eps) = Y
  intro hY hS
  have hZ : ratPos.nn (M (M (M h h) (M ν ν)) P) :=
    ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq h) (ratPos.nn_sq ν)) hP
  have h4 : ratPos.nn (M (M (M h h) (M h h)) (M ν ν)) :=
    ratPos.nn_mul _ _ (ratPos.nn_sq (M h h)) (ratPos.nn_sq ν)
  have p1 := nn8 _ (ratPos.nn_mul _ _ h4 ts)
  have p2 := ratPos.nn_mul _ _ h4 (ratPos.nn_mul _ _ (ratPos.nn_sq P) hH)
  have p3 := nn2 _ (ratPos.nn_mul _ _ hS (ratPos.nn_add _ _ hS (ratPos.nn_add _ _ (ratPos.nn_add _ _ hY hY)
    (ratPos.nn_add _ _ hZ hZ))))
  have p4 := nn2 _ (ratPos.nn_sq Y)
  have p5 := ratPos.nn_sq (M (M (M h h) (M ν ν)) P)
  have e : M (M F4 (M (M (M h h) (M ν ν)) P)) (A (M (M F4 (M h h)) (M C (M V Em))) (N Y))
      = A (A (A (A (M F8 (M (M (M (M h h) (M h h)) (M ν ν))
            (A (A (M F2 (M (M C P) (M V Em))) (M F2 (M (M H P) (M P Em)))) (N (M T T)))))
          (M (M (M (M h h) (M h h)) (M ν ν)) (M (M P P) (A (M ν ν) (N (M F16 (M H Em)))))))
          (M F2 (M (A (A (M (M F2 (M (M h h) ν)) T) (N Y)) (N (M (M (M h h) (M ν ν)) P)))
            (A (A (A (M (M F2 (M (M h h) ν)) T) (N Y)) (N (M (M (M h h) (M ν ν)) P)))
              (A (A Y Y) (A (M (M (M h h) (M ν ν)) P) (M (M (M h h) (M ν ν)) P)))))))
          (M F2 (M Y Y))) (M (M (M (M h h) (M ν ν)) P) (M (M (M h h) (M ν ν)) P)) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ p1 p2) p3) p4) p5

/-- **The statement.** For a midpoint that grew (Y >= 0) and a shell with 16 H_L E_m <= nu^2:
4 Z (4 h^2 C_L V E_m - Y) >= 0. -/
theorem mid_out3 (R L : Nat) (ν h eps : Q) (hν : ratPos.nn ν) (hh : ratPos.nn h) (a b : K3 → V)
    (gm : GoodState R (mid a b))
    (hr : ratPos.nn (A eps (N (lsumK (fun k => vnorm2 (cnRes R ν h a b k)) (box R)))))
    (hY : ratPos.nn (A (M (M F2 (M h ν)) (A (Ens R (mid a b)) (N (Ens R a)))) (N eps)))
    (hH : ratPos.nn (A (M ν ν) (N (M F16 (M (lsumK (LatTailQ.wH L) (box R)) (Ens R (mid a b))))))) :
    ratPos.nn (M (M F4 (M (M (M h h) (M ν ν)) (StretchSq.Pst R (mid a b))))
      (A (M (M F4 (M h h)) (M (lsumK (TriadSplit.chi L) (box R))
          (M (lsumK (TriadSplit.Vk (mid a b)) (box R)) (Ens R (mid a b)))))
        (N (A (M (M F2 (M h ν)) (A (Ens R (mid a b)) (N (Ens R a)))) (N eps))))) := by
  have ts := TriadSplit.triad_split R L (mid a b) gm
  have ee : enstrophy R (mid a b) = Ens R (mid a b) := GoodEnergy.qsum_eq _ (box R)
  rw [ee] at ts
  exact out_alg (Ens R a) (Ens R b) (Ens R (mid a b)) (StretchSq.Tst R (mid a b)) (StretchSq.Pst R (mid a b))
    _ _ _ eps h ν hν hh (StretchSq.pst_nn R (mid a b)) (step_gen R ν h eps a b hr) (conv2 R a b) hY ts hH

end MidOut3

#print axioms MidOut3.Ens
#print axioms MidOut3.gen_alg
#print axioms MidOut3.step_gen
#print axioms MidOut3.conv2
#print axioms MidOut3.nn2
#print axioms MidOut3.nn8
#print axioms MidOut3.out_alg
#print axioms MidOut3.mid_out3
