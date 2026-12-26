/-
  T330 piece 3050. found/Pnp3050 -- chain 3, step C3-7 s4 (TLA9e): the number tF n R ps fac f Lm of window 4's closed
  form as a TL term. tF = 3 * depth (2 (Lm + 1) |toSlots n R ps fac f|) and |toSlots| = n + |slots of f|. The slot count
  does not depend on the offset: a gate adds one slot, a MOD gate also one slot per piece of its certificate (slF,
  len_slF, len_toSlots). slOps computes it from the code, reading nPieces (fac m) from a constant table for m <= M as
  in Pnp3046 (sem_sl, den_slT); tFT puts it together with mulT and depthT of Pnp3048 (den_tFT).
    * slF, slL, len_slF, len_slL, len_toSlots, tabP, tabP_ok, slOps, sem_sl, semL_sl, slT, den_slT, tFT, den_tFT.
  CIC dependence: none.
-/
import found.Pnp3048
namespace Found.Pnp3050
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (addT den_add)
open Found.Pnp2989 (hdT den_hd)
open Found.Pnp815 (AF AFL)
open Found.Pnp821 (encA)
open Found.Pnp3023 (tkA semA semL run_tkA)
open Found.Pnp3025 (Ops alOf runT den_runT)
open Found.Pnp3031 (toksT den_toks)
open Found.Pnp3046 (numT den_numT natsT den_natsT nthD nthNT listOf tab_nth mods_mono)
open Found.Pnp3048 (mulT den_mulT depthT den_depthT)
open LibAccPrimeList (ModsOK ModsOKL)
open LibAccToLC (compF compL nPieces varSlots toSlots lenA len_pieces len_varSlots)
open LibAccSymClosedMD (tF)

section
variable (fac : Nat -> List (Nat × Nat))

mutual
/-- the number of slots of a formula. -/
def slF : AF -> Nat
  | .var _ => 0
  | .neg f => slF f
  | .andG l => slL l + 1
  | .orG l => slL l + 1
  | .modG m l => slL l + nPieces (fac m) + 1
def slL : AFL -> Nat
  | .nil => 0
  | .cons f l => slF f + slL l
end
end

section
variable (R : Nat) (ps : List Nat) (fac : Nat -> List (Nat × Nat))

mutual
theorem len_slF : forall (f : AF) (off : Nat), (compF R ps fac f off).1.length = slF fac f
  | .var _, _ => rfl
  | .neg f, off => len_slF f off
  | .andG l, off => (lenA _ _).trans (congrArg (fun x => x + 1) (len_slL l off))
  | .orG l, off => (lenA _ _).trans (congrArg (fun x => x + 1) (len_slL l off))
  | .modG m l, off => by
    show ((compL R ps fac l off).1 ++ (LibAccToLC.pieces R ps (Found.Pnp815.dpL l + 1) (compL R ps fac l off).2 (fac m) ++ _)).length = _
    rw [lenA, lenA, len_slL l off, len_pieces]
    rfl
theorem len_slL : forall (l : AFL) (off : Nat), (compL R ps fac l off).1.length = slL fac l
  | .nil, _ => rfl
  | .cons f l, off => (lenA _ _).trans
      (congr (congrArg Nat.add (len_slF f off)) (len_slL l (off + (compF R ps fac f off).1.length)))
end

theorem len_toSlots (n : Nat) (f : AF) : (toSlots n R ps fac f).length = n + slF fac f :=
  (lenA _ _).trans (congr (congrArg Nat.add (len_varSlots n)) (len_slF R ps fac f n))
end

/-- the table of nPieces (fac m) for m = 0..M. -/
def tabP (fac : Nat -> List (Nat × Nat)) (M : Nat) : List Nat := listOf (fun m => nPieces (fac m)) 0 (M + 1)

theorem tabP_ok (fac : Nat -> List (Nat × Nat)) (M m : Nat) (h : m <= M) : nthD (tabP fac M) m = nPieces (fac m) :=
  (tab_nth _ (M + 1) 0 m (Nat.succ_le_succ h)).trans (congrArg (fun j => nPieces (fac j)) (Nat.zero_add m))

variable {G : List Ty}

/-- the slot-count algebra over a constant table L. -/
def slOps (L : List Nat) : Ops G .nat :=
  { opVar := .zero, opNeg := .var .z, opAnd := .succ (.var .z), opOr := .succ (.var .z),
    opMod := .succ (addT (.var .z) (nthNT (natsT L) (.var (.s .z)))), opNil := .zero,
    opCons := addT (.var .z) (.var (.s .z)), opDflt := .zero }

mutual
theorem sem_sl (fac : Nat -> List (Nat × Nat)) (L : List Nat) (r : Env G) :
    forall f : AF, ModsOK (fun m => nthD L m = nPieces (fac m)) f -> semA (alOf (slOps L) r) f = slF fac f
  | .var _, _ => rfl
  | .neg f, h => sem_sl fac L r f h
  | .andG l, h => congrArg Nat.succ (semL_sl fac L r l h)
  | .orG l, h => congrArg Nat.succ (semL_sl fac L r l h)
  | .modG m l, h =>
    (congrArg Nat.succ (den_add (G := .nat :: .nat :: G) (.var .z) (nthNT (natsT L) (.var (.s .z)))
      (.cons (t := .nat) (semL (alOf (slOps L) r) l) (.cons (t := .nat) m r)))).trans
    (congrArg Nat.succ (congr (congrArg Nat.add (semL_sl fac L r l h.2))
      ((congrArg (fun a : List Nat => nthD a m) (den_natsT (H := .nat :: .nat :: G) _ L)).trans h.1)))
theorem semL_sl (fac : Nat -> List (Nat × Nat)) (L : List Nat) (r : Env G) :
    forall l : AFL, ModsOKL (fun m => nthD L m = nPieces (fac m)) l -> semL (alOf (slOps L) r) l = slL fac l
  | .nil, _ => rfl
  | .cons f l, h => (den_add (G := .nat :: .nat :: G) (.var .z) (.var (.s .z))
      (.cons (t := .nat) (semA (alOf (slOps L) r) f) (.cons (t := .nat) (semL (alOf (slOps L) r) l) r))).trans
      (congr (congrArg Nat.add (sem_sl fac L r f h.1)) (semL_sl fac L r l h.2))
end

/-- the slot count of the formula whose code is bits. -/
def slT (L : List Nat) (bits : Tm G (.list .bool)) : Tm G .nat := hdT .zero (runT (slOps L) (toksT bits) .nil)

theorem den_slT (fac : Nat -> List (Nat × Nat)) (M : Nat) (bits : Tm G (.list .bool)) (r : Env G) (f : AF)
    (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (slT (tabP fac M) bits) r = slF fac f := by
  rw [slT, den_hd, den_runT, den_toks bits r f hb]
  refine (congrArg (fun L : List (Ty.D .nat) => lcase (den (Tm.zero (G := G)) r) (fun x _ => x) L)
    (run_tkA (alOf (slOps (tabP fac M)) r) f [] [])).trans ?_
  exact sem_sl fac (tabP fac M) r f (mods_mono _ _ (fun m h => tabP_ok fac M m h) f hm)

/-- tF n R ps fac f Lm as a term. -/
def tFT (L : List Nat) (n : Tm G .nat) (Lm : Tm G .nat) (bits : Tm G (.list .bool)) : Tm G .nat :=
  mulT (numT 3) (depthT (mulT (mulT (numT 2) (.succ Lm)) (addT n (slT L bits))))

/-- **tF from the bit code, by TL terms.** -/
theorem den_tFT (R : Nat) (ps : List Nat) (fac : Nat -> List (Nat × Nat)) (M : Nat) (n Lm : Tm G .nat)
    (bits : Tm G (.list .bool)) (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (tFT (tabP fac M) n Lm bits) r = tF (den n r) R ps fac f (den Lm r) := by
  show den (mulT (numT 3) (depthT (mulT (mulT (numT 2) (.succ Lm)) (addT n (slT (tabP fac M) bits))))) r =
    Nat.mul 3 (LibAccAmpDepth.depth (Nat.mul (Nat.mul 2 (Nat.succ (den Lm r))) (toSlots (den n r) R ps fac f).length))
  rw [den_mulT, den_numT, den_depthT, den_mulT, den_mulT, den_numT, den_add, den_slT fac M bits r f hb hm]
  exact congrArg (fun x : Nat => Nat.mul 3 (LibAccAmpDepth.depth (Nat.mul (Nat.mul 2 (Nat.succ (den Lm r))) x)))
    (len_toSlots R ps fac (den n r) f).symm

end Found.Pnp3050

#print axioms Found.Pnp3050.len_slF
#print axioms Found.Pnp3050.len_slL
#print axioms Found.Pnp3050.len_toSlots
#print axioms Found.Pnp3050.tabP_ok
#print axioms Found.Pnp3050.sem_sl
#print axioms Found.Pnp3050.semL_sl
#print axioms Found.Pnp3050.den_slT
#print axioms Found.Pnp3050.den_tFT
