/-
  lib/acc/AccSatT.lean — T46 shared library, P vs NP cell 3 support (round 1153, request of window 5).
  Table versions of the satisfiability table LibAccSatD.satL / satF with no function arguments: the factor
  certificates are read from the list facTab M = [facF 0, ..., facF M] and the seeds from
  seedTab e B t Q = [seedD e B t 0, ..., seedD e B t (Q - 1)] (lookups lk, lkS fall back to the closed functions
  beyond the table end). Every certificate-dependent definition (compF/compL, maxEF/maxEL, psUp, toSlots, tF,
  vecsOf, PF, LF, FF, LD, FD, LM, FM) gets a table twin, and the twins agree with the originals:
    satLT_eq : satLT n' k M B f = satL n' k M B f
    satFT_eq : satFT n' k M B f c = satF n' k M B f c
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatD
namespace LibAccSatT
set_option autoImplicit false
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI
  LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort
  LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne
  LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField
  LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer
  LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound LibAccMixedSize LibAccMixedBX LibAccMixedClosedB
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd LibAccSymModel LibAccRestrict LibAccSatTable LibAccSymModel LibAccModelTr LibAccFactor LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccSeedD LibAccSatD

/-! ## Tables with a fallback (the fallback is a closed function call, never a function argument). -/

/-- certificate lookup: position i + m of the table, falling back to facF beyond its end. -/
def lkFo : List (List (Nat × Nat)) → Nat → Nat → List (Nat × Nat)
  | [] => fun i m => facF (i + m)
  | a :: T => fun i m => match m with
    | 0 => a
    | m + 1 => lkFo T (i + 1) m

def tabF (i : Nat) : Nat → List (List (Nat × Nat))
  | 0 => []
  | k + 1 => facF i :: tabF (i + 1) k

theorem lkFo_tab : ∀ k i m, lkFo (tabF i k) i m = facF (i + m)
  | 0, _, _ => rfl
  | k + 1, i, 0 => rfl
  | k + 1, i, m + 1 => by
    show lkFo (tabF (i + 1) k) (i + 1) m = facF (i + (m + 1))
    rw [lkFo_tab k (i + 1) m, Nat.add_right_comm i 1 m]
    rfl

/-- the certificate table [facF 0, ..., facF M]. -/
def facTab (M : Nat) : List (List (Nat × Nat)) := tabF 0 (M + 1)

/-- table lookup. -/
def lk (T : List (List (Nat × Nat))) (m : Nat) : List (Nat × Nat) := lkFo T 0 m

theorem lk_facTab (M m : Nat) : lk (facTab M) m = facF m := by
  show lkFo (tabF 0 (M + 1)) 0 m = facF m
  rw [lkFo_tab, Nat.zero_add]

/-- seed lookup with fallback seedD e B t. -/
def lkSo (e B t : Nat) : List (List (List (List Nat))) → Nat → Nat → List (List (List Nat))
  | [] => fun i m => seedD e B t (i + m)
  | a :: T => fun i m => match m with
    | 0 => a
    | m + 1 => lkSo e B t T (i + 1) m

def tabS (e B t i : Nat) : Nat → List (List (List (List Nat)))
  | 0 => []
  | k + 1 => seedD e B t i :: tabS e B t (i + 1) k

theorem lkSo_tab (e B t : Nat) : ∀ k i m, lkSo e B t (tabS e B t i k) i m = seedD e B t (i + m)
  | 0, _, _ => rfl
  | k + 1, i, 0 => rfl
  | k + 1, i, m + 1 => by
    show lkSo e B t (tabS e B t (i + 1) k) (i + 1) m = seedD e B t (i + (m + 1))
    rw [lkSo_tab e B t k (i + 1) m, Nat.add_right_comm i 1 m]
    rfl

/-- the seed table [seedD e B t 0, ..., seedD e B t (Q - 1)]. -/
def seedTab (e B t Q : Nat) : List (List (List (List Nat))) := tabS e B t 0 Q

def lkS (e B t : Nat) (ST : List (List (List (List Nat)))) (m : Nat) : List (List (List Nat)) := lkSo e B t ST 0 m

theorem lkS_seedTab (e B t Q m : Nat) : lkS e B t (seedTab e B t Q) m = seedD e B t m := by
  show lkSo e B t (tabS e B t 0 Q) 0 m = seedD e B t m
  rw [lkSo_tab, Nat.zero_add]

/-! ## Table versions of the certificate-dependent definitions. -/

section
variable (R : Nat) (ps : List Nat) (T : List (List (Nat × Nat)))

mutual
def compFT : AF → Nat → List Slot × (Nat × Bool)
  | .var i, _ => ([], (i, false))
  | .neg f, off => ((compFT f off).1, ((compFT f off).2.1, !(compFT f off).2.2))
  | .andG l, off => ((compLT l off).1 ++ [(tMain R (dpL l + 1), (GK.andK, (compLT l off).2))],
      (off + (compLT l off).1.length, false))
  | .orG l, off => ((compLT l off).1 ++ [(tMain R (dpL l + 1), (GK.orK, (compLT l off).2))],
      (off + (compLT l off).1.length, false))
  | .modG m l, off => ((compLT l off).1 ++ (pieces R ps (dpL l + 1) (compLT l off).2 (lk T m) ++
      [(tMain R (dpL l + 1), (GK.orK, pwires (off + (compLT l off).1.length) (nPieces (lk T m))))]),
      (off + (compLT l off).1.length + nPieces (lk T m), false))
def compLT : AFL → Nat → List Slot × List (Nat × Bool)
  | .nil, _ => ([], [])
  | .cons f l, off => ((compFT f off).1 ++ (compLT l (off + (compFT f off).1.length)).1,
      (compFT f off).2 :: (compLT l (off + (compFT f off).1.length)).2)
end

mutual
def maxEFT : AF → Nat
  | .var _ => 0
  | .neg f => maxEFT f
  | .andG l => maxELT l
  | .orG l => maxELT l
  | .modG m l => maxN (facMaxE (lk T m)) (maxELT l)
def maxELT : AFL → Nat
  | .nil => 0
  | .cons f l => maxN (maxEFT f) (maxELT l)
end

mutual
theorem compFT_eq (hT : ∀ m, lk T m = facF m) : ∀ (f : AF) (off : Nat), compFT R ps T f off = compF R ps facF f off
  | .var _, _ => rfl
  | .neg f, off => by
    show ((compFT R ps T f off).1, ((compFT R ps T f off).2.1, !(compFT R ps T f off).2.2))
      = ((compF R ps facF f off).1, ((compF R ps facF f off).2.1, !(compF R ps facF f off).2.2))
    rw [compFT_eq hT f off]
  | .andG l, off => by
    show ((compLT R ps T l off).1 ++ [(tMain R (dpL l + 1), (GK.andK, (compLT R ps T l off).2))],
      (off + (compLT R ps T l off).1.length, false)) = ((compL R ps facF l off).1 ++ [(tMain R (dpL l + 1), (GK.andK, (compL R ps facF l off).2))],
      (off + (compL R ps facF l off).1.length, false))
    rw [compLT_eq hT l off]
  | .orG l, off => by
    show ((compLT R ps T l off).1 ++ [(tMain R (dpL l + 1), (GK.orK, (compLT R ps T l off).2))],
      (off + (compLT R ps T l off).1.length, false)) = ((compL R ps facF l off).1 ++ [(tMain R (dpL l + 1), (GK.orK, (compL R ps facF l off).2))],
      (off + (compL R ps facF l off).1.length, false))
    rw [compLT_eq hT l off]
  | .modG m l, off => by
    show ((compLT R ps T l off).1 ++ (pieces R ps (dpL l + 1) (compLT R ps T l off).2 (lk T m) ++
      [(tMain R (dpL l + 1), (GK.orK, pwires (off + (compLT R ps T l off).1.length) (nPieces (lk T m))))]),
      (off + (compLT R ps T l off).1.length + nPieces (lk T m), false)) =
      ((compL R ps facF l off).1 ++ (pieces R ps (dpL l + 1) (compL R ps facF l off).2 (facF m) ++
      [(tMain R (dpL l + 1), (GK.orK, pwires (off + (compL R ps facF l off).1.length) (nPieces (facF m))))]),
      (off + (compL R ps facF l off).1.length + nPieces (facF m), false))
    rw [compLT_eq hT l off, hT m]
theorem compLT_eq (hT : ∀ m, lk T m = facF m) : ∀ (l : AFL) (off : Nat), compLT R ps T l off = compL R ps facF l off
  | .nil, _ => rfl
  | .cons f l, off => by
    show ((compFT R ps T f off).1 ++ (compLT R ps T l (off + (compFT R ps T f off).1.length)).1,
      (compFT R ps T f off).2 :: (compLT R ps T l (off + (compFT R ps T f off).1.length)).2) =
      ((compF R ps facF f off).1 ++ (compL R ps facF l (off + (compF R ps facF f off).1.length)).1,
      (compF R ps facF f off).2 :: (compL R ps facF l (off + (compF R ps facF f off).1.length)).2)
    rw [compFT_eq hT f off, compLT_eq hT l _]
end

mutual
theorem maxEFT_eq (hT : ∀ m, lk T m = facF m) : ∀ f : AF, maxEFT T f = maxEF facF f
  | .var _ => rfl
  | .neg f => maxEFT_eq hT f
  | .andG l => maxELT_eq hT l
  | .orG l => maxELT_eq hT l
  | .modG m l => by
    show maxN (facMaxE (lk T m)) (maxELT T l) = maxN (facMaxE (facF m)) (maxEL facF l)
    rw [hT m, maxELT_eq hT l]
theorem maxELT_eq (hT : ∀ m, lk T m = facF m) : ∀ l : AFL, maxELT T l = maxEL facF l
  | .nil => rfl
  | .cons f l => by
    show maxN (maxEFT T f) (maxELT T l) = maxN (maxEF facF f) (maxEL facF l)
    rw [maxEFT_eq hT f, maxELT_eq hT l]
end

end

def psUpT (T : List (List (Nat × Nat))) : Nat → List Nat
  | 0 => []
  | M + 1 => facPs (lk T (M + 1)) ++ psUpT T M

theorem psUpT_eq (T : List (List (Nat × Nat))) (hT : ∀ m, lk T m = facF m) : ∀ M, psUpT T M = psUp facF M
  | 0 => rfl
  | M + 1 => by
    show facPs (lk T (M + 1)) ++ psUpT T M = facPs (facF (M + 1)) ++ psUp facF M
    rw [hT, psUpT_eq T hT M]

def toSlotsT (n R : Nat) (ps : List Nat) (T : List (List (Nat × Nat))) (f : AF) : List Slot :=
  varSlots n ++ (compFT R ps T f n).1

def tFT (n R : Nat) (ps : List Nat) (T : List (List (Nat × Nat))) (f : AF) (Lm : Nat) : Nat :=
  3 * depth (2 * (Lm + 1) * (toSlotsT n R ps T f).length)

def vecsOfT (e B t : Nat) (ST : List (List (List (List Nat)))) : GL → List (List (List (List Nat)))
  | [] => []
  | (_, k, _, _) :: Gl => lkS e B t ST k :: vecsOfT e B t ST Gl

theorem vecsOfT_eq (e B t : Nat) (ST : List (List (List (List Nat)))) (hS : ∀ m, lkS e B t ST m = seedD e B t m) :
    ∀ Gl : GL, vecsOfT e B t ST Gl = vecsOf (seedD e B t) Gl
  | [] => rfl
  | (a, k, b, c) :: Gl => by
    show lkS e B t ST k :: vecsOfT e B t ST Gl = seedD e B t k :: vecsOf (seedD e B t) Gl
    rw [hS, vecsOfT_eq e B t ST hS Gl]

section
variable (n R : Nat) (ps : List Nat) (T : List (List (Nat × Nat))) (f : AF) (kd B Lm : Nat) (ST : List (List (List (List Nat))))

def PFT :=
  prodL' (vecsOfT (eOf B) B (tFT n R ps T f Lm) ST (glOf (toSlotsT n R ps T f) R ps kd B (tFT n R ps T f Lm) (Lm + 1)))

def LFT : List (List Nat) :=
  symS (layerOf (toSlotsT n R ps T f) (Lm + 1)) (kAt R ps kd (Lm + 1)) B (tFT n R ps T f Lm)
    (glOf (toSlotsT n R ps T f) R ps kd B (tFT n R ps T f Lm) Lm)
    (bdOf (maxEFT T f) (glOf (toSlotsT n R ps T f) R ps kd B (tFT n R ps T f Lm) (Lm + 1))) (compFT R ps T f n).2.1
    (PFT n R ps T f kd B Lm ST)

def FFT (c : Nat) : Bool :=
  xb (majZ (lenS (PFT n R ps T f kd B Lm ST))
      (nest (msOf (glOf (toSlotsT n R ps T f) R ps kd B (tFT n R ps T f Lm) (Lm + 1))
        (bdOf (maxEFT T f) (glOf (toSlotsT n R ps T f) R ps kd B (tFT n R ps T f Lm) (Lm + 1))) 1
        (lenS (PFT n R ps T f kd B Lm ST))) (Int.ofNat c))) (compFT R ps T f n).2.2

theorem toSlotsT_eq (hT : ∀ m, lk T m = facF m) : toSlotsT n R ps T f = toSlots n R ps facF f := by
  show varSlots n ++ (compFT R ps T f n).1 = varSlots n ++ (compF R ps facF f n).1
  rw [compFT_eq R ps T hT]

theorem tFT_eq (hT : ∀ m, lk T m = facF m) : tFT n R ps T f Lm = tF n R ps facF f Lm := by
  show 3 * depth (2 * (Lm + 1) * (toSlotsT n R ps T f).length) = 3 * depth (2 * (Lm + 1) * (toSlots n R ps facF f).length)
  rw [toSlotsT_eq n R ps T f hT]

theorem PFT_eq (hT : ∀ m, lk T m = facF m) (hS : ∀ m, lkS (eOf B) B (tF n R ps facF f Lm) ST m = seedD (eOf B) B (tF n R ps facF f Lm) m) : PFT n R ps T f kd B Lm ST = PF n R ps facF f kd B Lm (seedD (eOf B) B (tF n R ps facF f Lm)) := by
  show prodL' (vecsOfT (eOf B) B (tFT n R ps T f Lm) ST (glOf (toSlotsT n R ps T f) R ps kd B (tFT n R ps T f Lm) (Lm + 1)))
    = prodL' (vecsOf (seedD (eOf B) B (tF n R ps facF f Lm)) (glOf (toSlots n R ps facF f) R ps kd B (tF n R ps facF f Lm) (Lm + 1)))
  rw [tFT_eq n R ps T f Lm hT, toSlotsT_eq n R ps T f hT, vecsOfT_eq _ _ _ ST hS]

theorem LFT_eq (hT : ∀ m, lk T m = facF m) (hS : ∀ m, lkS (eOf B) B (tF n R ps facF f Lm) ST m = seedD (eOf B) B (tF n R ps facF f Lm) m) : LFT n R ps T f kd B Lm ST = LF n R ps facF f kd B Lm (seedD (eOf B) B (tF n R ps facF f Lm)) := by
  show symS (layerOf (toSlotsT n R ps T f) (Lm + 1)) (kAt R ps kd (Lm + 1)) B (tFT n R ps T f Lm)
    (glOf (toSlotsT n R ps T f) R ps kd B (tFT n R ps T f Lm) Lm)
    (bdOf (maxEFT T f) (glOf (toSlotsT n R ps T f) R ps kd B (tFT n R ps T f Lm) (Lm + 1))) (compFT R ps T f n).2.1
    (PFT n R ps T f kd B Lm ST) = symS (layerOf (toSlots n R ps facF f) (Lm + 1)) (kAt R ps kd (Lm + 1)) B (tF n R ps facF f Lm)
    (glOf (toSlots n R ps facF f) R ps kd B (tF n R ps facF f Lm) Lm)
    (bdOf (maxEF facF f) (glOf (toSlots n R ps facF f) R ps kd B (tF n R ps facF f Lm) (Lm + 1))) (compF R ps facF f n).2.1
    (PF n R ps facF f kd B Lm (seedD (eOf B) B (tF n R ps facF f Lm)))
  rw [PFT_eq n R ps T f kd B Lm ST hT hS, tFT_eq n R ps T f Lm hT, toSlotsT_eq n R ps T f hT, maxEFT_eq T hT f, compFT_eq R ps T hT]

theorem FFT_eq (hT : ∀ m, lk T m = facF m) (hS : ∀ m, lkS (eOf B) B (tF n R ps facF f Lm) ST m = seedD (eOf B) B (tF n R ps facF f Lm) m) (c : Nat) : FFT n R ps T f kd B Lm ST c = FF n R ps facF f kd B Lm (seedD (eOf B) B (tF n R ps facF f Lm)) c := by
  show xb (majZ (lenS (PFT n R ps T f kd B Lm ST))
      (nest (msOf (glOf (toSlotsT n R ps T f) R ps kd B (tFT n R ps T f Lm) (Lm + 1))
        (bdOf (maxEFT T f) (glOf (toSlotsT n R ps T f) R ps kd B (tFT n R ps T f Lm) (Lm + 1))) 1
        (lenS (PFT n R ps T f kd B Lm ST))) (Int.ofNat c))) (compFT R ps T f n).2.2 =
    xb (majZ (lenS (PF n R ps facF f kd B Lm (seedD (eOf B) B (tF n R ps facF f Lm))))
      (nest (msOf (glOf (toSlots n R ps facF f) R ps kd B (tF n R ps facF f Lm) (Lm + 1))
        (bdOf (maxEF facF f) (glOf (toSlots n R ps facF f) R ps kd B (tF n R ps facF f Lm) (Lm + 1))) 1
        (lenS (PF n R ps facF f kd B Lm (seedD (eOf B) B (tF n R ps facF f Lm))))) (Int.ofNat c))) (compF R ps facF f n).2.2
  rw [PFT_eq n R ps T f kd B Lm ST hT hS, tFT_eq n R ps T f Lm hT, toSlotsT_eq n R ps T f hT, maxEFT_eq T hT f, compFT_eq R ps T hT]

end

/-! ## The table versions of the AND list and SYM function of the satisfiability table. -/

def LDT (n R : Nat) (ps : List Nat) (T : List (List (Nat × Nat))) (f : AF) (kd B Q : Nat) : List (List Nat) :=
  LFT n R ps T f kd B (LmOf R (dpA f)) (seedTab (eOf B) B (tFT n R ps T f (LmOf R (dpA f))) Q)

def FDT (n R : Nat) (ps : List Nat) (T : List (List (Nat × Nat))) (f : AF) (kd B Q : Nat) (c : Nat) : Bool :=
  FFT n R ps T f kd B (LmOf R (dpA f)) (seedTab (eOf B) B (tFT n R ps T f (LmOf R (dpA f))) Q) c

theorem LDT_eq (n R : Nat) (ps : List Nat) (T : List (List (Nat × Nat))) (f : AF) (kd B Q : Nat) (hT : ∀ m, lk T m = facF m) :
    LDT n R ps T f kd B Q = LD n R ps facF f kd B := by
  show LFT n R ps T f kd B (LmOf R (dpA f)) (seedTab (eOf B) B (tFT n R ps T f (LmOf R (dpA f))) Q) = _
  rw [tFT_eq n R ps T f _ hT]
  exact LFT_eq n R ps T f kd B _ _ hT (fun m => lkS_seedTab _ _ _ Q m)

theorem FDT_eq (n R : Nat) (ps : List Nat) (T : List (List (Nat × Nat))) (f : AF) (kd B Q : Nat) (hT : ∀ m, lk T m = facF m)
    (c : Nat) : FDT n R ps T f kd B Q c = FD n R ps facF f kd B c := by
  show FFT n R ps T f kd B (LmOf R (dpA f)) (seedTab (eOf B) B (tFT n R ps T f (LmOf R (dpA f))) Q) c = _
  rw [tFT_eq n R ps T f _ hT]
  exact FFT_eq n R ps T f kd B _ _ hT (fun m => lkS_seedTab _ _ _ Q m) c

/-- the AND list of acc_sym_model with tables (certificates of 1..M, seeds of 0..M). -/
def LMT (n M B : Nat) (f : AF) : List (List Nat) :=
  LDT (n + 1) (psUpT (facTab M) M).length (psUpT (facTab M) M) (facTab M) (wrapA (tr n f)) 1 B (M + 1)

def FMT (n M B : Nat) (f : AF) (c : Nat) : Bool :=
  FDT (n + 1) (psUpT (facTab M) M).length (psUpT (facTab M) M) (facTab M) (wrapA (tr n f)) 1 B (M + 1) c

theorem LMT_eq (n M B : Nat) (f : AF) : LMT n M B f = LM n M B f := by
  show LDT (n + 1) (psUpT (facTab M) M).length (psUpT (facTab M) M) (facTab M) (wrapA (tr n f)) 1 B (M + 1)
    = LD (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) 1 B
  rw [psUpT_eq (facTab M) (lk_facTab M) M]
  exact LDT_eq _ _ _ _ _ _ _ _ (lk_facTab M)

theorem FMT_eq (n M B : Nat) (f : AF) (c : Nat) : FMT n M B f c = FM n M B f c := by
  show FDT (n + 1) (psUpT (facTab M) M).length (psUpT (facTab M) M) (facTab M) (wrapA (tr n f)) 1 B (M + 1) c
    = FD (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) 1 B c
  rw [psUpT_eq (facTab M) (lk_facTab M) M]
  exact FDT_eq _ _ _ _ _ _ _ _ (lk_facTab M) c

/-- **The satisfiability table with tables instead of function arguments.** -/
def satLT (n' k M B : Nat) (f : AF) : List (List Nat) := prune n' (LMT n' M B (orRest k f))

def satFT (n' k M B : Nat) (f : AF) (c : Nat) : Bool := FMT n' M B (orRest k f) c

theorem satLT_eq (n' k M B : Nat) (f : AF) : satLT n' k M B f = satL n' k M B f := by
  show prune n' (LMT n' M B (orRest k f)) = prune n' (LM n' M B (orRest k f))
  rw [LMT_eq]

theorem satFT_eq (n' k M B : Nat) (f : AF) (c : Nat) : satFT n' k M B f c = satF n' k M B f c :=
  FMT_eq n' M B (orRest k f) c

end LibAccSatT

#print axioms LibAccSatT.lkFo_tab
#print axioms LibAccSatT.lk_facTab
#print axioms LibAccSatT.lkSo_tab
#print axioms LibAccSatT.lkS_seedTab
#print axioms LibAccSatT.compFT_eq
#print axioms LibAccSatT.compLT_eq
#print axioms LibAccSatT.maxEFT_eq
#print axioms LibAccSatT.maxELT_eq
#print axioms LibAccSatT.psUpT_eq
#print axioms LibAccSatT.vecsOfT_eq
#print axioms LibAccSatT.toSlotsT_eq
#print axioms LibAccSatT.tFT_eq
#print axioms LibAccSatT.PFT_eq
#print axioms LibAccSatT.LFT_eq
#print axioms LibAccSatT.FFT_eq
#print axioms LibAccSatT.LDT_eq
#print axioms LibAccSatT.FDT_eq
#print axioms LibAccSatT.LMT_eq
#print axioms LibAccSatT.FMT_eq
#print axioms LibAccSatT.satLT_eq
#print axioms LibAccSatT.satFT_eq
