/-
  lib/MacMahonTP.lean — T46 shared library (G919d): MacMahon coefficient formula in the truncated polynomial ring R[q]/(q^{M+1}) (q = X), cancelling q^C.

    macmahon_tp    if d + C ≤ M, then [q^d] Σ_{b≤N} q^{(b+k)²+b²}[N;b+k]_{q²}[N;b]_{q²} = [q^d] q^{k²}[2N;N+k]_{q²}
                   (C = 2tri N + 2Nk, k ≤ N) — i.e. taking M large gives equal coefficients in every degree: the zᵏ coefficient of the MacMahon form
                   Π_{n≤N}(1 + q^{2n−1}z)(1 + q^{2n−1}/z) = Σ_{|k|≤N} q^{k²}[2N; N+k]_{q²} zᵏ (k ≥ 0; k < 0 by z ↔ 1/z).
  Completes the finite version of agent3's request (truncated Jacobi triple product). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MacMahon
import lib.TPShift

namespace LibMacMahonTP
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibTPShift LibMacMahon

variable {R : Type} (K : CRing R)

/-- **MacMahon (truncated ring, q = X).** -/
theorem macmahon_tp (N k M : Nat) (hk : k ≤ N) (d : Nat) (hd : d + (tri N + tri N + (N * k + N * k)) ≤ M) :
    coeff K M (sum (toSemi (tpR K M)) (fun b => (tpR K M).mul (pw (tpR K M) (X K M) ((b + k) * (b + k) + b * b))
        ((tpR K M).mul (gb (tpR K M) ((tpR K M).mul (X K M) (X K M)) N (b + k)) (gb (tpR K M) ((tpR K M).mul (X K M) (X K M)) N b)))
        (rng (N + 1))) d
      = coeff K M ((tpR K M).mul (pw (tpR K M) (X K M) (k * k)) (gb (tpR K M) ((tpR K M).mul (X K M) (X K M)) (N + N) (N + k))) d := by
  have h := macmahon_scaled (tpR K M) (X K M) N k hk
  rw [(tpR K M).mul_comm (pw (tpR K M) (X K M) _) _, (tpR K M).mul_comm (pw (tpR K M) (X K M) _) _] at h
  exact cancel_Xpow K M _ _ _ h d hd

end LibMacMahonTP

#print axioms LibMacMahonTP.macmahon_tp
