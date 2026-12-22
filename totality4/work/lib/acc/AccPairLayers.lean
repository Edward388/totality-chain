/-
  lib/acc/AccPairLayers.lean — T46 shared library, P vs NP cell 5' (round 492, the block-pair argument at every
  depth). Layered MOD_m circuits: layer l, gate g reads pre l g x = sw (A l g) x n + sum_j CW l g j * (gate j of
  layer l-1) and emits H l g (pre mod m); the output is T of the sum of the top layer d mod m (CL). reachL l g b:
  gate g of layer l reaches block b through nonzero weights mod m. A gate not reaching c does not see block c
  (oneA), one not reaching b does not see block b (oneB), by induction on the layer; with AccPairAbs.pair_abs every
  block pair has a top gate reaching both (pair_layers), and for fkM, k*k <= k + sum over top gates of R_g^2
  (dep_layers_fk).
    pre, CL, reachL, oneA, oneB, pair_layers, dep_layers_fk
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairAbs
namespace LibAccPairLayers
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccPairTouch (anyT anyT_true anyT_false)
open LibAccPairCount (pair_count)
open LibAccPairModM (embM tchM fkM fk_embM)
open LibAccPairModM3 (nzM botA botB gsum_md term_zero nz_false)
open LibAccPairAbs (pair_abs)

/-- pre-activation of gate g of layer l. -/
def pre (m n : Nat) (R : Nat → Nat) (A CW H : Nat → Nat → Nat → Nat) (x : Nat → Bool) : Nat → Nat → Nat
  | 0, g => sw (A 0 g) x n
  | l + 1, g => sw (A (l + 1) g) x n + gsum (fun j => CW (l + 1) g j * H l j (md m (pre m n R A CW H x l j))) (R l)

/-- a layered MOD_m circuit of top layer d. -/
def CL (m n d : Nat) (R : Nat → Nat) (A CW H : Nat → Nat → Nat → Nat) (T : Nat → Bool) (x : Nat → Bool) : Bool :=
  T (md m (gsum (fun g => H d g (md m (pre m n R A CW H x d g))) (R d)))

def reachL (m : Nat) (R : Nat → Nat) (A CW : Nat → Nat → Nat → Nat) (b : Nat) : Nat → Nat → Bool
  | 0, g => tchM m (A 0 g) b
  | l + 1, g => tchM m (A (l + 1) g) b || anyT (fun j => nzM m (CW (l + 1) g j) && reachL m R A CW b l j) (R l)

theorem oneA (m : Nat) (hpos : 0 < m) (n : Nat) (R : Nat → Nat) (A CW H : Nat → Nat → Nat → Nat) (b c : Nat) :
    ∀ l g, reachL m R A CW c l g = false → ∀ w z z' : Nat → Bool,
      md m (pre m n R A CW H (embM m b c w z) l g) = md m (pre m n R A CW H (embM m b c w z') l g)
  | 0, g, hr, w, z, z' => botA m hpos n b c (A 0 g) hr w z z'
  | l + 1, g, hr, w, z, z' => by
    have hr' : (tchM m (A (l + 1) g) c || anyT (fun j => nzM m (CW (l + 1) g j) && reachL m R A CW c l j) (R l)) = false := hr
    cases h1 : tchM m (A (l + 1) g) c
    · rw [h1, Bool.false_or] at hr'
      show md m (sw (A (l + 1) g) (embM m b c w z) n + gsum (fun j => CW (l + 1) g j * H l j (md m (pre m n R A CW H (embM m b c w z) l j))) (R l))
        = md m (sw (A (l + 1) g) (embM m b c w z') n + gsum (fun j => CW (l + 1) g j * H l j (md m (pre m n R A CW H (embM m b c w z') l j))) (R l))
      rw [md_add hpos, botA m hpos n b c (A (l + 1) g) h1 w z z',
        gsum_md m hpos _ (fun j => CW (l + 1) g j * H l j (md m (pre m n R A CW H (embM m b c w z') l j))) (R l) (fun j hj => by
          have p := anyT_false _ (R l) hr' j hj
          cases hz : nzM m (CW (l + 1) g j)
          · exact term_zero m hpos _ _ _ (nz_false m hz)
          · rw [hz, Bool.true_and] at p
            rw [oneA m hpos n R A CW H b c l j p w z z']),
        ← md_add hpos]
    · rw [h1, Bool.true_or] at hr'; exact Bool.noConfusion hr'

theorem oneB (m : Nat) (hpos : 0 < m) (n : Nat) (R : Nat → Nat) (A CW H : Nat → Nat → Nat → Nat) (b c : Nat) :
    ∀ l g, reachL m R A CW b l g = false → ∀ w w' z : Nat → Bool,
      md m (pre m n R A CW H (embM m b c w z) l g) = md m (pre m n R A CW H (embM m b c w' z) l g)
  | 0, g, hr, w, w', z => botB m hpos n b c (A 0 g) hr w w' z
  | l + 1, g, hr, w, w', z => by
    have hr' : (tchM m (A (l + 1) g) b || anyT (fun j => nzM m (CW (l + 1) g j) && reachL m R A CW b l j) (R l)) = false := hr
    cases h1 : tchM m (A (l + 1) g) b
    · rw [h1, Bool.false_or] at hr'
      show md m (sw (A (l + 1) g) (embM m b c w z) n + gsum (fun j => CW (l + 1) g j * H l j (md m (pre m n R A CW H (embM m b c w z) l j))) (R l))
        = md m (sw (A (l + 1) g) (embM m b c w' z) n + gsum (fun j => CW (l + 1) g j * H l j (md m (pre m n R A CW H (embM m b c w' z) l j))) (R l))
      rw [md_add hpos, botB m hpos n b c (A (l + 1) g) h1 w w' z,
        gsum_md m hpos _ (fun j => CW (l + 1) g j * H l j (md m (pre m n R A CW H (embM m b c w' z) l j))) (R l) (fun j hj => by
          have p := anyT_false _ (R l) hr' j hj
          cases hz : nzM m (CW (l + 1) g j)
          · exact term_zero m hpos _ _ _ (nz_false m hz)
          · rw [hz, Bool.true_and] at p
            rw [oneB m hpos n R A CW H b c l j p w w' z]),
        ← md_add hpos]
    · rw [h1, Bool.true_or] at hr'; exact Bool.noConfusion hr'

/-- **At every depth each block pair needs a top gate reaching both blocks.** -/
theorem pair_layers (m : Nat) (hpos : 0 < m) (n d : Nat) (R : Nat → Nat) (A CW H : Nat → Nat → Nat → Nat)
    (T : Nat → Bool) (b c : Nat)
    (hc : ∀ y z : Nat → Bool, CL m n d R A CW H T (embM m b c y z) = LibAccPairTouch.ipB y z m) :
    ∃ g, g < R d ∧ reachL m R A CW b d g = true ∧ reachL m R A CW c d g = true := by
  cases hk : anyT (fun g => reachL m R A CW b d g && reachL m R A CW c d g) (R d)
  · exfalso
    have no2 := anyT_false _ (R d) hk
    exact pair_abs m hpos (R d) (fun g x => pre m n R A CW H x d g) (H d) T b c (fun g => !reachL m R A CW c d g)
      (fun g _ ha w z z' => by
        cases e : reachL m R A CW c d g
        · exact oneA m hpos n R A CW H b c d g e w z z'
        · rw [e] at ha; exact Bool.noConfusion ha)
      (fun g hg ha w w' z => by
        have hcg : reachL m R A CW c d g = true := by
          cases e : reachL m R A CW c d g
          · rw [e] at ha; exact Bool.noConfusion ha
          · rfl
        have w2 := no2 g hg
        rw [hcg, Bool.and_true] at w2
        exact oneB m hpos n R A CW H b c d g w2 w w' z)
      hc
  · obtain ⟨g, hg, hb2⟩ := anyT_true _ (R d) hk
    refine ⟨g, hg, ?_, ?_⟩
    · cases e : reachL m R A CW b d g
      · rw [e] at hb2; exact Bool.noConfusion hb2
      · rfl
    · cases e : reachL m R A CW c d g
      · rw [e, Bool.and_false] at hb2; exact Bool.noConfusion hb2
      · rfl

/-- **Layered MOD_m circuits for fkM.** -/
theorem dep_layers_fk (m : Nat) (hpos : 0 < m) (n d k : Nat) (R : Nat → Nat) (A CW H : Nat → Nat → Nat → Nat)
    (T : Nat → Bool) (hC : ∀ x, CL m n d R A CW H T x = fkM m x k) :
    k * k ≤ k + gsum (fun g => gsum (fun b => ind (reachL m R A CW b d g)) k
      * gsum (fun b => ind (reachL m R A CW b d g)) k) (R d) := by
  apply pair_count k (R d) (fun g b => reachL m R A CW b d g)
  intro b c hbk hck hne
  match Nat.lt_or_ge b c with
  | .inl l => exact pair_layers m hpos n d R A CW H T b c (fun y z => (hC _).trans (fk_embM m k b c l hck y z))
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    obtain ⟨g0, hg, h1, h2⟩ := pair_layers m hpos n d R A CW H T c b (fun y z => (hC _).trans (fk_embM m k c b l hbk y z))
    exact ⟨g0, hg, h2, h1⟩

end LibAccPairLayers

#print axioms LibAccPairLayers.oneA
#print axioms LibAccPairLayers.oneB
#print axioms LibAccPairLayers.pair_layers
#print axioms LibAccPairLayers.dep_layers_fk
