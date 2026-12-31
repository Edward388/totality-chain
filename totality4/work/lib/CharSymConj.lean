/-
  lib/CharSymConj.lean — T46 shared library, cycle 741 (G636): similarity invariance of the Sym² · Sym³ coefficients (2×2).

    iota_s2, iota_s3   ι (Sym^k A)_{ij} = (Sym^k (ιA))_{ij}
    s2_congr, s3_congr equal entries ⇒ equal
    c_s2_sim           PQ = I ⇒ c_k(Sym²(PAQ)) = c_k(Sym²A)   (any k)
    c_s3_sim           PQ = I ⇒ c_k(Sym³(PAQ)) = c_k(Sym³A)
  Lean 4 core only, no axioms.
-/
import lib.CharKron
import lib.SymConj

namespace LibCharSymConj
open DetChain LibRing LibSum LibDet LibTPoly LibTPChar LibSym2 LibSym3

variable {R : Type} (K : CRing R)

theorem iota_s2 (k : Nat) (A : Nat → Nat → R) (i j : Nat) :
    iota K k (s2 K A i j) = s2 (tpR K k) (fun a b => iota K k (A a b)) i j := by
  unfold s2; dsimp only
  generalize Nat.beq i 0 = b1; generalize Nat.beq i 1 = b2; generalize Nat.beq j 0 = b3; generalize Nat.beq j 1 = b4
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> dsimp only [cond] <;>
    repeat (first | rw [iota_mul K k] | rw [iota_add K k] | rw [iota_one K k])

theorem iota_s3 (k : Nat) (A : Nat → Nat → R) (i j : Nat) :
    iota K k (s3 K A i j) = s3 (tpR K k) (fun a b => iota K k (A a b)) i j := by
  unfold s3; dsimp only
  generalize Nat.beq i 0 = b1; generalize Nat.beq i 1 = b2; generalize Nat.beq i 2 = b5
  generalize Nat.beq j 0 = b3; generalize Nat.beq j 1 = b4; generalize Nat.beq j 2 = b6
  cases b1 <;> cases b2 <;> cases b5 <;> cases b3 <;> cases b4 <;> cases b6 <;> dsimp only [cond] <;>
    repeat (first | rw [iota_mul K k] | rw [iota_add K k] | rw [iota_one K k])

theorem s2_congr {S : Type} (L : CRing S) (M N : Nat → Nat → S) (h : ∀ a b, M a b = N a b) (i j : Nat) :
    s2 L M i j = s2 L N i j := by
  unfold s2; rw [h 0 0, h 0 1, h 1 0, h 1 1]

theorem s3_congr {S : Type} (L : CRing S) (M N : Nat → Nat → S) (h : ∀ a b, M a b = N a b) (i j : Nat) :
    s3 L M i j = s3 L N i j := by
  unfold s3; rw [h 0 0, h 0 1, h 1 0, h 1 1]

theorem c_s2_sim (k : Nat) (P Q A : LibMat.Mat R)
    (hPQ : ∀ i j, i < 2 → j < 2 → LibMat.mmul (toSemi K) 2 P Q i j = idM K i j) :
    LibCharPolyC.c K k 3 (s2 K (LibMat.mmul (toSemi K) 2 (LibMat.mmul (toSemi K) 2 P A) Q)) = LibCharPolyC.c K k 3 (s2 K A) := by
  cases Nat.lt_or_ge k (3 + 1) with
  | inr hk => exact (LibCoefMult.c_vanish K _ _ k hk).trans (LibCoefMult.c_vanish K _ _ k hk).symm
  | inl hk =>
    apply LibCharTransfer.c_transfer K _ k hk
    have hPQT : ∀ i j, i < 2 → j < 2 → LibMat.mmul (toSemi (tpR K k)) 2 (fun a b => iota K k (P a b)) (fun a b => iota K k (Q a b)) i j = idM (tpR K k) i j :=
      fun i j hi hj => by
        rw [← LibCharSim.mmul_map K k 2 P Q i j, hPQ i j hi hj]
        exact LibDetHom.idM_map K (tpR K k) (iota K k) (iota_add K k) (iota_mul K k) (iota_neg K k) (iota_zero K k) (iota_one K k) i j
    have hs := LibSymConj.s2_conj_det (tpR K k) (fun a b => iota K k (P a b)) (fun a b => iota K k (Q a b)) (fun a b => iota K k (A a b)) hPQT (X K k)
    refine Eq.trans (det_ext (tpR K k) _ _ _ (fun p q _ _ => ?_)) (hs.trans (det_ext (tpR K k) _ _ _ (fun p q _ _ => ?_)))
    · show (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) (iota K k (s2 K _ p q))))
        = (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) (s2 (tpR K k) _ p q)))
      exact congrArg (fun z => (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) z)))
        ((iota_s2 K k _ p q).trans (s2_congr (tpR K k) _ _ (fun a b => LibCharKron.mmul3_map K k 2 P A Q a b) p q))
    · show (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) (s2 (tpR K k) _ p q)))
        = (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) (iota K k (s2 K _ p q))))
      exact congrArg (fun z => (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) z))) (iota_s2 K k A p q).symm

theorem c_s3_sim (k : Nat) (P Q A : LibMat.Mat R)
    (hPQ : ∀ i j, i < 2 → j < 2 → LibMat.mmul (toSemi K) 2 P Q i j = idM K i j) :
    LibCharPolyC.c K k 4 (s3 K (LibMat.mmul (toSemi K) 2 (LibMat.mmul (toSemi K) 2 P A) Q)) = LibCharPolyC.c K k 4 (s3 K A) := by
  cases Nat.lt_or_ge k (4 + 1) with
  | inr hk => exact (LibCoefMult.c_vanish K _ _ k hk).trans (LibCoefMult.c_vanish K _ _ k hk).symm
  | inl hk =>
    apply LibCharTransfer.c_transfer K _ k hk
    have hPQT : ∀ i j, i < 2 → j < 2 → LibMat.mmul (toSemi (tpR K k)) 2 (fun a b => iota K k (P a b)) (fun a b => iota K k (Q a b)) i j = idM (tpR K k) i j :=
      fun i j hi hj => by
        rw [← LibCharSim.mmul_map K k 2 P Q i j, hPQ i j hi hj]
        exact LibDetHom.idM_map K (tpR K k) (iota K k) (iota_add K k) (iota_mul K k) (iota_neg K k) (iota_zero K k) (iota_one K k) i j
    have hs := LibSymConj.s3_conj_det (tpR K k) (fun a b => iota K k (P a b)) (fun a b => iota K k (Q a b)) (fun a b => iota K k (A a b)) hPQT (X K k)
    refine Eq.trans (det_ext (tpR K k) _ _ _ (fun p q _ _ => ?_)) (hs.trans (det_ext (tpR K k) _ _ _ (fun p q _ _ => ?_)))
    · show (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) (iota K k (s3 K _ p q))))
        = (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) (s3 (tpR K k) _ p q)))
      exact congrArg (fun z => (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) z)))
        ((iota_s3 K k _ p q).trans (s3_congr (tpR K k) _ _ (fun a b => LibCharKron.mmul3_map K k 2 P A Q a b) p q))
    · show (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) (s3 (tpR K k) _ p q)))
        = (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) (iota K k (s3 K _ p q))))
      exact congrArg (fun z => (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) z))) (iota_s3 K k A p q).symm

end LibCharSymConj

#print axioms LibCharSymConj.iota_s2
#print axioms LibCharSymConj.iota_s3
#print axioms LibCharSymConj.s3_congr
#print axioms LibCharSymConj.c_s2_sim
#print axioms LibCharSymConj.c_s3_sim

#print axioms LibCharSymConj.s2_congr
