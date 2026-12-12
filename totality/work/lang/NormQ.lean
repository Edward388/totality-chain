/-
  lang/NormQ — g divides its norm (Trager norms, LGL P2d-0, T4). In Q = S[y]/(G), G = h ++ [1] monic of degree
  m' + 1 over a ring S with a zero test (lang/PolQuotZ), with N(g) = det T_g (lang/MulMat) and ι : S → Q:
      ι(N(g)) = g · W   for some W ∈ Q.                                                       (norm_dvd_q)
  The columns of ι(T_g), weighted by 1, θ, θ², …, sum on the row j to Σ_i θ^i ι(coord_i(g θ^j)) = g θ^j
  (MulMat.expand), so lang/NormDvd applies over Q after found/Mot55.det_map.
    comb_w        Σ_s a θ^s ι(F s j) = a · Ssum (Horner form)
    norm_dvd_q    the theorem
  Lean 4 core plus lang/MulMat; proofs by hand (lib_ring), no axioms.
-/
import lang.MulMat

namespace NormQ

open DetChain DetN
open Found.Mot55 (RHom mapCol mapC det_map)
open Found.Mot60 (ZTest)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open MulMat (coord Ssum pwQ Tcol colsF TM normQ expand len_colsF)

variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

/-- the weighted columns a, aθ, aθ², … of ι(F) sum to a · Ssum. -/
theorem comb_w (j : Nat) : ∀ (t : Nat) (a : QT K Z h) (F : Nat → Nat → R),
    comb (qRing K Z h) (zipL (NormDvd.wL (qRing K Z h) (theta K Z h) a t) (mapC K (qRing K Z h) (iota K Z h) (colsF F t))) j
      = (qRing K Z h).mul a (Ssum K Z h t (fun s => F s j))
  | 0, a, _ => by
    show (qRing K Z h).zero = (qRing K Z h).mul a (qRing K Z h).zero
    rw [mul_zero (qRing K Z h)]
  | t + 1, a, F => by
    have ih := comb_w j t ((qRing K Z h).mul a (theta K Z h)) (fun i => F (i + 1))
    show (qRing K Z h).add ((qRing K Z h).mul a ((iota K Z h).f (F 0 j)))
        ((qRing K Z h).mul (qRing K Z h).one
          (comb (qRing K Z h) (zipL (NormDvd.wL (qRing K Z h) (theta K Z h) ((qRing K Z h).mul a (theta K Z h)) t)
            (mapC K (qRing K Z h) (iota K Z h) (colsF (fun i => F (i + 1)) t))) j))
      = (qRing K Z h).mul a ((qRing K Z h).add ((iota K Z h).f (F 0 j))
          ((qRing K Z h).mul (theta K Z h) (Ssum K Z h t (fun s => F (s + 1) j))))
    rw [ih]
    show (qRing K Z h).add ((qRing K Z h).mul a ((iota K Z h).f (F 0 j)))
        ((qRing K Z h).mul (qRing K Z h).one
          ((qRing K Z h).mul ((qRing K Z h).mul a (theta K Z h)) (Ssum K Z h t (fun s => F (s + 1) j))))
      = _
    lib_ring

/-- **g divides its norm**: ι(N(g)) = g · W. -/
theorem norm_dvd_q (m' : Nat) (hh : h.length = m' + 1) (g : QT K Z h) :
    Exists fun W : QT K Z h => (iota K Z h).f (normQ K Z h g) = (qRing K Z h).mul g W := by
  refine ⟨det (qRing K Z h) (m' + 1) ((fun j => pwQ K Z h j) ::
    mapC K (qRing K Z h) (iota K Z h) (colsF (fun i => Tcol K Z h g (i + 1)) m')), ?_⟩
  have hlen : (mapC K (qRing K Z h) (iota K Z h) (colsF (fun i => Tcol K Z h g (i + 1)) m')).length = m' :=
    (len_map' _ _).trans (len_colsF m' _)
  have hl : (mapCol K (qRing K Z h) (iota K Z h) (Tcol K Z h g 0) ::
      mapC K (qRing K Z h) (iota K Z h) (colsF (fun i => Tcol K Z h g (i + 1)) m')).length = m' + 1 :=
    congrArg (· + 1) hlen
  have hcond : ∀ j, j < m' + 1 →
      comb (qRing K Z h) (((qRing K Z h).one, mapCol K (qRing K Z h) (iota K Z h) (Tcol K Z h g 0)) ::
        zipL (NormDvd.wL (qRing K Z h) (theta K Z h) (theta K Z h)
          (mapC K (qRing K Z h) (iota K Z h) (colsF (fun i => Tcol K Z h g (i + 1)) m')).length)
          (mapC K (qRing K Z h) (iota K Z h) (colsF (fun i => Tcol K Z h g (i + 1)) m'))) j
        = (qRing K Z h).mul g (NormDvd.pw (qRing K Z h) (theta K Z h) j) := by
    intro j _
    rw [hlen]
    have ex := expand K Z h ((qRing K Z h).mul g (pwQ K Z h j))
    rw [hh] at ex
    show (qRing K Z h).add ((qRing K Z h).mul (qRing K Z h).one ((iota K Z h).f (Tcol K Z h g 0 j)))
        ((qRing K Z h).mul (qRing K Z h).one
          (comb (qRing K Z h) (zipL (NormDvd.wL (qRing K Z h) (theta K Z h) (theta K Z h) m')
            (mapC K (qRing K Z h) (iota K Z h) (colsF (fun i => Tcol K Z h g (i + 1)) m'))) j))
      = (qRing K Z h).mul g (pwQ K Z h j)
    rw [comb_w K Z h j m' (theta K Z h) (fun i => Tcol K Z h g (i + 1))]
    have e : (qRing K Z h).add ((qRing K Z h).mul (qRing K Z h).one ((iota K Z h).f (Tcol K Z h g 0 j)))
        ((qRing K Z h).mul (qRing K Z h).one
          ((qRing K Z h).mul (theta K Z h) (Ssum K Z h m' (fun s => Tcol K Z h g (s + 1) j))))
        = Ssum K Z h (m' + 1) (fun s => coord K Z h s ((qRing K Z h).mul g (pwQ K Z h j))) := by
      show _ = (qRing K Z h).add ((iota K Z h).f (Tcol K Z h g 0 j))
        ((qRing K Z h).mul (theta K Z h) (Ssum K Z h m' (fun s => Tcol K Z h g (s + 1) j)))
      lib_ring
    rw [e, ex]
  show (iota K Z h).f (det K h.length (colsF (Tcol K Z h g) h.length)) = _
  rw [hh, det_map K (qRing K Z h) (iota K Z h) (m' + 1)]
  exact NormDvd.norm_dvd (qRing K Z h) (m' + 1) (mapCol K (qRing K Z h) (iota K Z h) (Tcol K Z h g 0))
    (mapC K (qRing K Z h) (iota K Z h) (colsF (fun i => Tcol K Z h g (i + 1)) m')) hl (theta K Z h) g hcond

end NormQ

#print axioms NormQ.comb_w
#print axioms NormQ.norm_dvd_q
