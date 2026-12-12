/-
  T330 piece 753. found/Pnp753 -- the block check of the guessed skeleton and values is sound
  (route (a)-2, step (v'): what the existential guess of the PPST simulation must pass).

  The local rule F2 (Pnp752) depends on the skeleton only up to its block (F2_loc, pointwise in the
  predecessor values, so no function extensionality): rdC reads H at the block and at earlier
  touchers (rdC_loc); the rebuilt start configurations are register-wise equal, so the runs agree
  (Pnp20.run_eqv). skel_sound2 is Pnp737.skel_sound with this pointwise locality. Hence a guessed
  skeleton H with H 0 the true first entry and values u that pass every local rule F2 under H and
  every skeleton check H (j + 1) = (u j).2 are the true skeleton and the true run (check_sound).
    * fL_congr, rdC_loc, win_eqv, outL_loc, skN_congr, F2_loc, skel_sound2, check_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp752

namespace Found.Pnp753

open Found.Pnp20 (Ins Cfg run Eqv run_eqv)
open Found.Pnp57 (ProgOK)
open Found.Pnp692 (lastB lastB_some)
open Found.Pnp707 (segI)
open Found.Pnp690 (look look_congr)
open Found.Pnp731 (nthC)
open Found.Pnp738 (mkL)
open Found.Pnp740 (nthP skL skT touchH lastH_loc)
open Found.Pnp741 (prH prH_lt prH_loc nthA)
open Found.Pnp743 (Val valT gLL nthLL v0 rdC)
open Found.Pnp746 (winCfg mkL_congr)
open Found.Pnp749 (fL outC outL)
open Found.Pnp750 (skN skL_congr)
open Found.Pnp752 (V2 F2 v2 mapFst gLL_congr F2_true)

theorem fL_congr (f g : Nat -> Option Bool) : forall lo n, (forall i, f i = g i) -> fL f lo n = fL g lo n
  | _, 0, _ => rfl
  | lo, n + 1, h => by
    show f lo :: fL f (lo + 1) n = g lo :: fL g (lo + 1) n
    rw [h lo, fL_congr f g (lo + 1) n h]

theorem rdC_loc (c : Cfg) (b : Nat) (H H' : Nat -> List (Prod Nat Nat)) (vals : List Val) (w : Nat)
    (h : forall m, m <= w -> H m = H' m) (r i : Nat) : rdC c b H vals w r i = rdC c b H' vals w r i := by
  have hl : forall m, m < w -> H m = H' m := fun m hm => h m (Nat.le_of_lt hm)
  unfold rdC
  rw [h w (Nat.le_refl w), lastH_loc b H H' r _ w hl]
  cases e : lastB (touchH b H' r (segI b (nthP (H' w) r).1 +
      (match Nat.beq (segI b i) (segI b (nthP (H' w) r).1) with | true => 0 | false => 1))) w with
  | none => rfl
  | some w' =>
    show nthC _ (i - segI b (nthP (H w') r).1 * b) = nthC _ (i - segI b (nthP (H' w') r).1 * b)
    rw [h w' (Nat.le_of_lt (lastB_some _ w w' e).1)]

theorem win_eqv (c : Cfg) (b : Nat) (H H' : Nat -> List (Prod Nat Nat)) (vals : List Val) (w : Nat)
    (h : forall m, m <= w -> H m = H' m) : Eqv (winCfg c b H vals w) (winCfg c b H' vals w) := by
  refine And.intro rfl (fun r => ?_)
  show mkL (fun e => rdC c b H vals w r ((nthP (H w) r).1 + e)) (nthP (H w) r).2 =
    mkL (fun e => rdC c b H' vals w r ((nthP (H' w) r).1 + e)) (nthP (H' w) r).2
  rw [h w (Nat.le_refl w)]
  exact mkL_congr _ _ _ (fun e _ => rdC_loc c b H H' vals w h r _)

theorem outL_loc (p : List Ins) (b : Nat) (c : Cfg) (H H' : Nat -> List (Prod Nat Nat)) (vals : List Val) (w : Nat)
    (h : forall m, m <= w -> H m = H' m) (r : Nat) : outL p b c H vals w r = outL p b c H' vals w r := by
  have hE := run_eqv p b _ _ (win_eqv c b H H' vals w h)
  unfold outL
  rw [h w (Nat.le_refl w), hE.2 r]
  refine fL_congr _ _ _ _ (fun i => ?_)
  unfold outC
  rw [h w (Nat.le_refl w), rdC_loc c b H H' vals w h r i, hE.2 r]

theorem skN_congr (b : Nat) (f g : Nat -> Nat) (k : Nat) (h : forall r, r < k -> f r = g r) : skN b f k = skN b g k :=
  skL_congr _ _ k (fun r hr => by
    show (f r - b, f r - (f r - b)) = (g r - b, g r - (g r - b))
    rw [h r hr])

theorem F2_loc (p : List Ins) (b : Nat) (c : Cfg) (k : Nat) (H H' : Nat -> List (Prod Nat Nat)) :
    forall w, (forall m, m <= w -> H m = H' m) -> forall vals, F2 p b c k H w vals = F2 p b c k H' w vals
  | 0, _, _ => rfl
  | j + 1, h, vals => by
    have hE := run_eqv p b _ _ (win_eqv c b H H' (mapFst vals) (j + 1) h)
    show (((run p b (winCfg c b H (mapFst vals) (j + 1))).pc, gLL (fun r => outL p b c H (mapFst vals) (j + 1) r) k),
      skN b (fun r => (nthP (H (j + 1)) r).1 + ((run p b (winCfg c b H (mapFst vals) (j + 1))).regs r).length) k) =
      (((run p b (winCfg c b H' (mapFst vals) (j + 1))).pc, gLL (fun r => outL p b c H' (mapFst vals) (j + 1) r) k),
      skN b (fun r => (nthP (H' (j + 1)) r).1 + ((run p b (winCfg c b H' (mapFst vals) (j + 1))).regs r).length) k)
    rw [hE.1, gLL_congr _ _ k (fun r _ => outL_loc p b c H H' (mapFst vals) (j + 1) h r)]
    have hs : skN b (fun r => (nthP (H (j + 1)) r).1 + ((run p b (winCfg c b H (mapFst vals) (j + 1))).regs r).length) k =
        skN b (fun r => (nthP (H' (j + 1)) r).1 + ((run p b (winCfg c b H' (mapFst vals) (j + 1))).regs r).length) k :=
      skN_congr b _ _ k (fun r _ => by rw [h (j + 1) (Nat.le_refl _), hE.2 r])
    rw [hs]

/-- Pnp737.skel_sound with the locality of the rule pointwise in the predecessor values. -/
theorem skel_sound2 {α σ : Type} (pr : (Nat -> σ) -> Nat -> List Nat) (F : (Nat -> σ) -> Nat -> List α -> α)
    (sk : α -> σ) (s0 : σ)
    (hpr : forall H j i, i ∈ pr H j -> i < j)
    (lpr : forall H H' j, (forall m, m <= j -> H m = H' m) -> pr H j = pr H' j)
    (lF : forall H H' j, (forall m, m <= j -> H m = H' m) -> forall vs, F H j vs = F H' j vs)
    (v : Nat -> α) (Ht : Nat -> σ) (hv : forall j, v j = F Ht j (look v (pr Ht j)))
    (ht0 : Ht 0 = s0) (hts : forall j, Ht (j + 1) = sk (v j))
    (u : Nat -> α) (H : Nat -> σ) (hu : forall j, u j = F H j (look u (pr H j)))
    (h0 : H 0 = s0) (hs : forall j, H (j + 1) = sk (u j)) :
    forall n, (forall j, j <= n -> H j = Ht j) /\ (forall j, j < n -> u j = v j)
  | 0 => by
    refine And.intro (fun j hj => ?_) (fun j hj => absurd hj (Nat.not_lt_zero j))
    cases j with
    | zero => rw [h0, ht0]
    | succ j => exact absurd hj (Nat.not_succ_le_zero j)
  | n + 1 => by
    have ih := skel_sound2 pr F sk s0 hpr lpr lF v Ht hv ht0 hts u H hu h0 hs n
    have un : u n = v n := by
      rw [hu n, hv n, lpr H Ht n ih.1, lF H Ht n ih.1]
      exact congrArg (F Ht n) (look_congr u v (pr Ht n) (fun i hi => ih.2 i (hpr Ht n i hi)))
    refine And.intro (fun j hj => ?_) (fun j hj => ?_)
    · cases Found.Pnp737.le_succ_cases j n hj with
      | inl hl => exact ih.1 j hl
      | inr he => rw [he, hs n, hts n, un]
    · cases Found.Pnp737.lt_succ_cases' j n hj with
      | inl hl => exact ih.2 j hl
      | inr he => rw [he]; exact un

/-- Guessed skeleton and values that pass every block check are the true ones. -/
theorem check_sound (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k : Nat) (hok : ProgOK p k)
    (u : Nat -> V2) (H : Nat -> List (Prod Nat Nat))
    (hu : forall j, u j = F2 p b c k H j (look u (prH b k H j)))
    (h0 : H 0 = skT p b c k 0) (hs : forall j, H (j + 1) = (u j).2) :
    forall n, (forall j, j <= n -> H j = skT p b c k j) /\ (forall j, j < n -> u j = v2 p b c k j) :=
  skel_sound2 (prH b k) (F2 p b c k) (fun x => x.2) (skT p b c k 0)
    (fun H j i hi => prH_lt b k H j i hi) (fun H H' j h => prH_loc b k H H' j h)
    (fun H H' j h vs => F2_loc p b c k H H' j h vs)
    (v2 p b c k) (skT p b c k) (F2_true p b hb c k hok) rfl (fun _ => rfl) u H hu h0 hs

end Found.Pnp753

#print axioms Found.Pnp753.fL_congr
#print axioms Found.Pnp753.rdC_loc
#print axioms Found.Pnp753.win_eqv
#print axioms Found.Pnp753.outL_loc
#print axioms Found.Pnp753.skN_congr
#print axioms Found.Pnp753.F2_loc
#print axioms Found.Pnp753.skel_sound2
#print axioms Found.Pnp753.check_sound
