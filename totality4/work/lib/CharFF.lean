/-
  lib/CharFF.lean — T46 shared library, cycle 337 (G14): the two orthogonality relations for multiplicative characters of a finite field.

  Finite field data (q − 1 = n + 1), generator g (CyclicFF.generator), values in an integral domain L, ζ^(n+1) = 1:
    nzL, nz_len, nz_dist, nz_mem     list of the nonzero elements (length q − 1)
    chi0 x                           χ(x) = ζ^(log x),  χ(0) = 0
    orth1                            ζ ≠ 1 ⇒ Σ_x χ(x) = 0                        (sum over elements)
    pw_swap                          (ζ^j)^m = (ζ^m)^j
    orth2                            ζ of order q − 1, x ≠ 0, 1 ⇒ Σ_{j<q−1} χ_{ζ^j}(x) = 0   (sum over characters)
  (Built on DLog.chi, CharOrth.char_orth·gS_zero.)
  Lean 4 core only, no axioms.
-/
import lib.CyclicFF
import lib.CharOrth
import lib.CubicCrit
import lib.PrimRoot

namespace LibCharFF
open DetChain LibRing LibSum LibSemi LibDist LibPoly LibLegSum LibOrd LibDLog LibCharOrth

variable {R : Type} [DecidableEq R] (K : CRing R)

def nzL (els : List R) : List R := filt (fun x => !decide (x = K.zero)) els

theorem nz_dist {els : List R} (hd : Dist els) : Dist (nzL K els) := dist_filt _ hd

theorem nz_mem {els : List R} (hall : ∀ x, x ∈ els) (x : R) (hx : x ≠ K.zero) : x ∈ nzL K els :=
  filt_mem (hall x) (by show (!decide (x = K.zero)) = true; rw [decide_eq_false hx]; rfl)

theorem nz_ne {els : List R} (x : R) (hx : x ∈ nzL K els) : x ≠ K.zero := fun e => by
  have := (mem_filt hx).2
  rw [e, decide_eq_true rfl] at this; exact Bool.noConfusion this

theorem nz_len {els : List R} {n : Nat} (hd : Dist els) (hall : ∀ x, x ∈ els) (hlen : els.length = n + 2) :
    (nzL K els).length = n + 1 := by
  have := len_filt_ne K.zero els (LibCubicCrit.dist_cnt K.zero els hd (hall _))
  unfold nzL; rw [hlen] at this; exact Nat.succ.inj this

variable {L : Type} (K' : CRing L)

theorem pw_eq' (a : L) : ∀ n, LibSemi.pw (toSemi K') a n = LibRing.pw K' a n
  | 0 => rfl
  | n + 1 => by
    show K'.mul (LibSemi.pw (toSemi K') a n) a = K'.mul (LibRing.pw K' a n) a
    rw [pw_eq' a n]

def chi0 (g : R) (N : Nat) (ζ : L) (x : R) : L := cond (decide (x = K.zero)) K'.zero (chi K K' g N ζ x)

/-- **Σ_x χ(x) = 0** (ζ ≠ 1). -/
theorem orth1 (hK : NoZD K) (hK' : NoZD K') (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
    (hlen : els.length = n + 2) {g : R} (ho : IsOrd (toSemi K) g (n + 1)) (ζ : L) (hN : LibRing.pw K' ζ (n + 1) = K'.one)
    (h1 : ζ ≠ K'.one) : sum (toSemi K') (chi0 K K' g (n + 1) ζ) els = K'.zero := by
  have hg := LibPrimRoot.ne_zero_of_ord K ho h10
  have hz : Dist (K.zero :: nzL K els) := ⟨fun y hy e => nz_ne K y hy e, nz_dist K hd⟩
  rw [sum_dist_eq K' _ els (K.zero :: nzL K els) hd hz (fun x _ => by
      by_cases e : x = K.zero
      · rw [e]; exact .head _
      · exact .tail _ (nz_mem K hall x e))
    (fun x _ => hall x)]
  show K'.add (chi0 K K' g (n + 1) ζ K.zero) (sum (toSemi K') (chi0 K K' g (n + 1) ζ) (nzL K els)) = K'.zero
  have e0 : chi0 K K' g (n + 1) ζ K.zero = K'.zero := by unfold chi0; rw [decide_eq_true rfl]; rfl
  rw [e0, sum_ext_mem (toSemi K') _ (chi K K' g (n + 1) ζ) _ (fun x hx => by
      unfold chi0; rw [decide_eq_false (nz_ne K x hx)]; rfl)]
  rw [char_orth K' K hK hK' hg ho (nzL K els) (nz_dist K hd) (nz_len K hd hall hlen) (nz_mem K hall) (nz_ne K) ζ hN h1]
  show K'.add K'.zero K'.zero = K'.zero; lib_ring

theorem pw_swap (ζ : L) (j : Nat) : ∀ m, LibRing.pw K' (LibRing.pw K' ζ j) m = LibRing.pw K' (LibRing.pw K' ζ m) j
  | 0 => by
    show K'.one = LibRing.pw K' K'.one j
    induction j with
    | zero => rfl
    | succ j ih => show K'.one = K'.mul (LibRing.pw K' K'.one j) K'.one; rw [← ih]; lib_ring
  | m + 1 => by
    show K'.mul (LibRing.pw K' (LibRing.pw K' ζ j) m) (LibRing.pw K' ζ j) = LibRing.pw K' (K'.mul (LibRing.pw K' ζ m) ζ) j
    rw [pw_swap ζ j m, LibCentralBinom2.pw_mul]

/-- **Σ_{j<q−1} χ_{ζ^j}(x) = 0** (ζ of order q − 1, x neither 0 nor 1). -/
theorem orth2 (hK : NoZD K) (hK' : NoZD K') (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
    (hlen : els.length = n + 2) {g : R} (ho : IsOrd (toSemi K) g (n + 1)) (ζ : L) (hz : IsOrd (toSemi K') ζ (n + 1))
    (x : R) (hx0 : x ≠ K.zero) (hx1 : x ≠ K.one) :
    gS K' (chi K K' g (n + 1) ζ x) (n + 1) = K'.zero := by
  have hg := LibPrimRoot.ne_zero_of_ord K ho h10
  obtain ⟨j, hj, ej⟩ := LibPrimGen.gen_all K hK hg ho (nzL K els) (nz_len K hd hall hlen) (nz_mem K hall) x hx0
  have ⟨e, lt⟩ := dlog_spec K g (n + 1) x ⟨j, hj, ej⟩
  have hm0 : dlog K g (n + 1) x ≠ 0 := fun h0 => hx1 (by rw [← e, h0]; rfl)
  apply gS_zero K' hK'
  · show LibRing.pw K' (LibRing.pw K' ζ (dlog K g (n + 1) x)) (n + 1) = K'.one
    rw [← pw_swap K' ζ (n + 1) (dlog K g (n + 1) x)]
    rw [show LibRing.pw K' ζ (n + 1) = K'.one from (pw_eq' K' ζ (n + 1)).symm.trans hz.2.1]
    exact (pw_swap K' K'.one 0 _).trans rfl
  · show LibRing.pw K' ζ (dlog K g (n + 1) x) ≠ K'.one
    rw [← pw_eq' K']; exact hz.2.2 _ (LibOrd.pos_of_ne_zero hm0) lt

end LibCharFF

#print axioms LibCharFF.nz_len
#print axioms LibCharFF.orth1
#print axioms LibCharFF.pw_swap
#print axioms LibCharFF.orth2

#print axioms LibCharFF.nz_dist
#print axioms LibCharFF.nz_mem
#print axioms LibCharFF.nz_ne
#print axioms LibCharFF.pw_eq'
