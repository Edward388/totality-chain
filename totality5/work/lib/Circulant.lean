/-
  lib/Circulant.lean — T46 shared library, cycle 377 (G52, G55): eigenvectors of circulant matrices, Fourier shift/modulation.

  Any commutative ring, w^N = 1, functions of period N:
    shift_thm     g(m) = f(m + s) ⇒ (Σ_m g(m) w^m) · w^s = Σ_m f(m) w^m
    modul_thm     Σ_m (u^m f(m)) w^m = Σ_m f(m) (uw)^m
    circ_eig      (Circ c)_ij = c(j + (N − i)), i < N ⇒ Σ_{j<N} C_ij w^j = (Σ_k c_k w^k) w^i
  (Using only FourierConv.shift_inv; circulant matrices are diagonal in the Fourier basis.)
  Lean 4 core only, no axioms.
-/
import lib.TridiagConst
import lib.FourierConv

namespace LibCirculant
open DetChain LibRing LibSum LibSemi LibLegSum

variable {R : Type} (K : CRing R)

/-- **Shift theorem.** -/
theorem shift_thm (N : Nat) (w : R) (hw : pw K w N = K.one) (f : Nat → R) (hf : ∀ m, f (m + N) = f m) (s : Nat) :
    K.mul (sum (toSemi K) (fun m => K.mul (f (m + s)) (pw K w m)) (rng N)) (pw K w s)
      = sum (toSemi K) (fun m => K.mul (f m) (pw K w m)) (rng N) := by
  rw [← LibFourierConv.shift_inv K N (fun l => K.mul (f l) (pw K w l)) (fun m => by
    show K.mul (f (m + N)) (pw K w (m + N)) = _
    rw [hf, LibFinFourier.pw_add_r K w m N, hw]; lib_ring) s]
  refine Eq.trans (sum_mul (toSemi K) (pw K w s) _ (rng N)) ?_
  exact sum_ext (toSemi K) _ _ (fun m => by
    show K.mul (K.mul (f (m + s)) (pw K w m)) (pw K w s) = K.mul (f (m + s)) (pw K w (m + s))
    rw [LibFinFourier.pw_add_r K w m s]; lib_ring) _

/-- **Modulation theorem.** -/
theorem modul_thm (N : Nat) (u w : R) (f : Nat → R) :
    sum (toSemi K) (fun m => K.mul (K.mul (pw K u m) (f m)) (pw K w m)) (rng N)
      = sum (toSemi K) (fun m => K.mul (f m) (pw K (K.mul u w) m)) (rng N) :=
  sum_ext (toSemi K) _ _ (fun m => by rw [LibCentralBinom2.pw_mul]; lib_ring) _

/-- **Eigenvector (w^i)_i of a circulant matrix, eigenvalue Σ_k c_k w^k.** -/
theorem circ_eig (N : Nat) (w : R) (hw : pw K w N = K.one) (c : Nat → R) (hc : ∀ m, c (m + N) = c m)
    (i : Nat) (hi : i < N) :
    sum (toSemi K) (fun j => K.mul (c (j + (N - i))) (pw K w j)) (rng N)
      = K.mul (sum (toSemi K) (fun k => K.mul (c k) (pw K w k)) (rng N)) (pw K w i) := by
  rw [← shift_thm K N w hw c hc (N - i)]
  have h2 : K.mul (pw K w (N - i)) (pw K w i) = K.one := by
    rw [← LibFinFourier.pw_add_r K w (N - i) i, LibNatSub.sub_add (Nat.le_of_lt hi), hw]
  generalize sum (toSemi K) (fun m => K.mul (c (m + (N - i))) (pw K w m)) (rng N) = T
  rw [show K.mul (K.mul T (pw K w (N - i))) (pw K w i) = K.mul T (K.mul (pw K w (N - i)) (pw K w i)) by lib_ring, h2]
  lib_ring

end LibCirculant

#print axioms LibCirculant.shift_thm
#print axioms LibCirculant.modul_thm
#print axioms LibCirculant.circ_eig
