/-
  lib/acc/AccFailDT.lean — T46 shared library, P vs NP cell 5' (round 1056, depth-d failure count with thresholds).
  Thresholds (lo, hi) per layer fix the big gates (reach size > hi; bigT) and band gates (reach size in (lo, hi];
  bandT); reach is propagated only through small gates (mkZ, tl, tc, zl_mkZ). E = inputs reached by band gates
  (EZ, Et); taking P = X - E makes the band condition ZOK automatic (band_lt, zok_mkZ). So AccFailDZ.failDZ gives:
  a MOD_6 circuit of any depth computing OR_n has |X| <= 10 F + |X ∩ E| for every input set X (failDT).
    TLay, tl, tc, bigT, bandT, mkZ, EZ, B0, Z0, Q1, Et (definitions); zl_mkZ, band_lt, zok_mkZ, failDT
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFailDZ
namespace LibAccFailDT
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum cntS selF)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up)
open LibAccHashAvg (cX)
open LibAccScaleSum (bad)
open LibAccDep2Wire (Ns)
open LibAccDep3Fail (orR orR_intro cX_split)
open LibAccLayAff (SLay)
open LibAccSepL (FB)
open LibAccFailD (rnext)
open LibAccFailDZ (ZLay zl mkLZ ZOK failDZ)

/-- a layer with its thresholds (lo, hi). -/
abbrev TLay := Lay × Nat × Nat

def tl : List TLay → List Lay
  | [] => []
  | (l, _, _) :: L => l :: tl L

/-- number of gates of the layer below the list's first layer (r at the top). -/
def tc (r : Nat) : List TLay → Nat
  | [] => r
  | ((R, _, _), _, _) :: _ => R

/-- big: reach size > hi; band: gate index below m, reach size in (lo, hi]. -/
def bigT (n hi : Nat) (pre : Nat → Nat → Bool) (i : Nat) : Bool := Nat.blt hi (cX (pre i) n)
def bandT (n m lo hi : Nat) (pre : Nat → Nat → Bool) (i : Nat) : Bool :=
  Nat.blt i m && !(Nat.blt hi (cX (pre i) n)) && Nat.blt lo (cX (pre i) n)

/-- the big/band layers from thresholds; reach propagated through gates that are neither. -/
def mkZ (n r : Nat) : List TLay → (Nat → Nat → Bool) → List ZLay
  | [], _ => []
  | ((R, w, h), lo, hi) :: L, Q =>
    ((R, w, h), bigT n hi (rnext R w Q), bandT n (tc r L) lo hi (rnext R w Q)) ::
      mkZ n r L (fun i j => !(bigT n hi (rnext R w Q) i || bandT n (tc r L) lo hi (rnext R w Q) i) && rnext R w Q i j)

/-- inputs reached by band gates of the upper layers. -/
def EZ (n r : Nat) : List TLay → (Nat → Nat → Bool) → Nat → Bool
  | [], _ => fun _ => false
  | ((R, w, _), lo, hi) :: L, Q => fun j =>
    orR (fun i => bandT n (tc r L) lo hi (rnext R w Q) i && rnext R w Q i j) (tc r L) ||
      EZ n r L (fun i j => !(bigT n hi (rnext R w Q) i || bandT n (tc r L) lo hi (rnext R w Q) i) && rnext R w Q i j) j

theorem zl_mkZ (n r : Nat) : ∀ (L : List TLay) (Q : Nat → Nat → Bool), zl (mkZ n r L Q) = tl L
  | [], _ => rfl
  | ((R, w, h), lo, hi) :: L, Q => by
    show (R, w, h) :: zl (mkZ n r L _) = (R, w, h) :: tl L
    rw [zl_mkZ n r L]

theorem band_lt (n m lo hi : Nat) (pre : Nat → Nat → Bool) (i : Nat) (h : bandT n m lo hi pre i = true) : i < m := by
  cases e : Nat.blt i m with
  | true => exact Nat.le_of_ble_eq_true e
  | false =>
    have : bandT n m lo hi pre i = false := by
      show (Nat.blt i m && _ && _) = false
      rw [e]; rfl
    rw [this] at h; exact Bool.noConfusion h

theorem zok_mkZ (P : Nat → Bool) (n r : Nat) : ∀ (L : List TLay) (Q : Nat → Nat → Bool),
    (∀ j, j < n → EZ n r L Q j = true → P j = false) → ZOK P n (mkZ n r L Q) Q
  | [], _, _ => trivial
  | ((R, w, h), lo, hi) :: L, Q, hE => by
    refine ⟨fun i j hj hz hr => hE j hj ?_, zok_mkZ P n r L _ (fun j hj e => hE j hj ?_)⟩
    · show (orR _ (tc r L) || _) = true
      rw [orR_intro _ (tc r L) i (band_lt _ _ _ _ _ i hz) (by rw [hz, hr]; rfl)]; rfl
    · show (orR _ (tc r L) || EZ n r L _ j) = true
      rw [e]; cases orR (fun i => bandT n (tc r L) lo hi (rnext R w Q) i && rnext R w Q i j) (tc r L) <;> rfl

def B0 (n hi0 : Nat) (ab : Nat → Nat → Nat) : Nat → Bool := bigT n hi0 (Ns ab)
def Z0 (n R0 lo0 hi0 : Nat) (ab : Nat → Nat → Nat) : Nat → Bool := bandT n R0 lo0 hi0 (Ns ab)
def Q1 (n R0 lo0 hi0 : Nat) (ab : Nat → Nat → Nat) (t j : Nat) : Bool :=
  !(B0 n hi0 ab t || Z0 n R0 lo0 hi0 ab t) && Ns ab t j
/-- all inputs reached by band gates (bottom and upper). -/
def Et (n r lo0 hi0 : Nat) (ab : Nat → Nat → Nat) (L : List TLay) (j : Nat) : Bool :=
  orR (fun t => Z0 n (tc r L) lo0 hi0 ab t && Ns ab t j) (tc r L) || EZ n r L (Q1 n (tc r L) lo0 hi0 ab) j

/-- **Failure count at any depth with thresholds (OR).** For a MOD_6 circuit of any depth computing OR_n, any input
    set X and thresholds (lo, hi) per layer (lo0, hi0 at the bottom): |X| <= 10 F + |X ∩ E|, where E = inputs reached
    by band gates and F - 1 = gates that are big or whose reach (through small gates) meets X - E twice. -/
theorem failDT (n r lo0 hi0 : Nat) (ab hb : Nat → Nat → Nat) (L : List TLay) (T : Nat → Bool) (X : Nat → Bool)
    (hc : ∀ x, T (md 6 (gsum (up (tl L) (fun t => bv n ab hb t x)) r)) = LibAccDavCover.anyT x n) :
    cX X n ≤ 10 * FB r ((((cntS (fun j => X j && !(Et n r lo0 hi0 ab L j)) n),
        (fun t i => ab t (selF (fun j => X j && !(Et n r lo0 hi0 ab L j)) n i)), hb),
        fun t => B0 n hi0 ab t || bad (Ns ab t) (fun j => X j && !(Et n r lo0 hi0 ab L j)) n) ::
      mkLZ (fun j => X j && !(Et n r lo0 hi0 ab L j)) n (mkZ n r L (Q1 n (tc r L) lo0 hi0 ab))
        (Q1 n (tc r L) lo0 hi0 ab)) +
      cX (fun j => Et n r lo0 hi0 ab L j && X j) n := by
  rw [cX_split X (Et n r lo0 hi0 ab L) n]
  refine Nat.add_le_add_right ?_ _
  have pf : ∀ j, Et n r lo0 hi0 ab L j = true → (X j && !(Et n r lo0 hi0 ab L j)) = false := by
    intro j e; rw [e]; cases X j <;> rfl
  refine failDZ n r ab hb (B0 n hi0 ab) (Z0 n (tc r L) lo0 hi0 ab) (mkZ n r L (Q1 n (tc r L) lo0 hi0 ab)) T _
    (fun t j _ hz hn => pf j ?_) (zok_mkZ _ n r L _ (fun j _ e => pf j ?_)) ?_
  · show (orR _ (tc r L) || _) = true
    rw [orR_intro _ (tc r L) t (band_lt _ _ _ _ _ t hz) (by rw [hz, hn]; rfl)]; rfl
  · show (orR _ (tc r L) || EZ n r L _ j) = true
    rw [e]; cases orR (fun t => Z0 n (tc r L) lo0 hi0 ab t && Ns ab t j) (tc r L) <;> rfl
  · intro x; rw [zl_mkZ]; exact hc x

end LibAccFailDT

#print axioms LibAccFailDT.zl_mkZ
#print axioms LibAccFailDT.band_lt
#print axioms LibAccFailDT.zok_mkZ
#print axioms LibAccFailDT.failDT
