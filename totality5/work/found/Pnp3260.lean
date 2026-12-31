/-
  T330 piece 3260. found/Pnp3260 -- chain 3, step C3-7 s4 (TLA9f-18t-4): the padding length. For the front
  environment r (E' = vl q (allZN m), p = q + 1, n' >= 1) with all numbers at most X and the list lengths q + 1 and
  n' at most N, a pad of length at least padNeed (q + 1) n' t (EW X N) = (q+1)^n' + ((q+1)^n' (q+1)^n')^t
  + envB W 14 + envB W 8 makes enc pad (code r) a padded input of the front program (rsfp_pad).
    * lenE, allBE, padNeed, rsfp_pad.
  CIC dependence: none.
-/
import found.Pnp3259
import found.Pnp983
namespace Found.Pnp3260
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3005 (allB)
open Found.Pnp3116 (vl len_vl)
open Found.Pnp3121 (vl_lt)
open Found.Pnp3240 (GI hvF)
open Found.Pnp3255 (RSFP)
open Found.Pnp3259 (EW envB env8_le envF_le)

theorem lenE (m : Nat) : (vl (LibEulerCrit.k m) (LibLegSum.allZN m)).length = LibEulerCrit.k m + 1 :=
  (len_vl _ _).trans ((Found.Pnp3088.map_len _ _).trans (Found.Pnp3257.len_rngA _))

theorem allBE (m : Nat) : allB (LibEulerCrit.k m) (vl (LibEulerCrit.k m) (LibLegSum.allZN m)) :=
  Found.Pnp3257.allB_of_lt _ _ (vl_lt _ _)

/-- the padding length the front program needs. -/
def padNeed (L n t W : Nat) : Nat :=
  Nat.pow L n + Nat.pow (Nat.pow L n * Nat.pow L n) t + envB W 14 + envB W 8

/-- **a pad of length padNeed gives a padded front input.** -/
theorem rsfp_pad (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (r : Env GI) (pad : List Bool) (X N : Nat)
    (hE : r.get .z = vl (LibEulerCrit.k m) (LibLegSum.allZN m)) (hpv : r.get (.s .z) = LibEulerCrit.k m + 1)
    (hn : Nat.le 1 (r.get (.s (.s .z))))
    (hX : Nat.le (LibEulerCrit.k m + 1) X) (h2 : Nat.le (r.get (.s (.s .z))) X) (h3 : Nat.le (r.get (.s (.s (.s .z)))) X)
    (h4 : Nat.le (r.get (.s (.s (.s (.s .z))))) X) (h5 : Nat.le (r.get (.s (.s (.s (.s (.s .z)))))) X)
    (hN1 : Nat.le (LibEulerCrit.k m + 1) N) (hN2 : Nat.le (r.get (.s (.s .z))) N)
    (hpad : Nat.le (padNeed (LibEulerCrit.k m + 1) (r.get (.s (.s .z))) (r.get (.s (.s (.s (.s (.s .z)))))) (EW X N)) pad.length) :
    RSFP (enc pad (cV (envCode r))) := by
  have ⟨g0, g, hg, hn', hgB⟩ := Found.Pnp3257.seed_shape m hp r hE hpv hn
  have hqX : LibEulerCrit.k m <= X := Nat.le_trans (Nat.le_succ _) hX
  have hlen : (r.get .z).length = LibEulerCrit.k m + 1 := (congrArg (fun l : List Nat => l.length) hE).trans (lenE m)
  have hEB : allB X (r.get .z) := hE ▸ Found.Pnp3005.allB_mono _ X hqX _ (allBE m)
  have hEl : (r.get .z).length <= N := hlen ▸ hN1
  have h1 : Nat.le (r.get (.s .z)) X := hpv ▸ hX
  have hgX : allB X (hvF r).2 := hg ▸ Found.Pnp3005.allB_mono _ X hqX _ hgB
  have hgl : (hvF r).2.length <= N := by
    rw [hg]
    exact Nat.le_trans (Nat.le_of_eq hn'.symm) hN2
  have hP := Nat.le_trans hpad (Found.Pnp983.le_enc pad (cV (envCode r)))
  have hA : forall a b c d : Nat, a <= a + b + c + d := fun a b c d =>
    Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_add_right _ c) (Nat.le_add_right _ d))
  have hB : forall a b c d : Nat, b <= a + b + c + d := fun a b c d =>
    Nat.le_trans (Nat.le_add_left b a) (Nat.le_trans (Nat.le_add_right _ c) (Nat.le_add_right _ d))
  have hC : forall a b c d : Nat, c <= a + b + c + d := fun a b c d =>
    Nat.le_trans (Nat.le_add_left c (a + b)) (Nat.le_add_right _ d)
  have hD : forall a b c d : Nat, d <= a + b + c + d := fun a b c d => Nat.le_add_left d (a + b + c)
  refine Found.Pnp3257.rsfp_of m hp r pad hE hpv hn ?_ ?_ ?_ ?_
  · rw [hlen]; exact Nat.le_trans (hA _ _ _ _) hP
  · rw [hlen]; exact Nat.le_trans (hB _ _ _ _) hP
  · exact Nat.le_trans (Nat.le_trans (env8_le X N r hEB hEl h1 h2 h3 h4 h5 hgX hgl) (hC _ _ _ _)) hP
  · exact Nat.le_trans (Nat.le_trans (envF_le X N (LibEulerCrit.k m) r hqX hEB hEl h1 h2 h3 h4 h5 hgl) (hD _ _ _ _)) hP

end Found.Pnp3260

#print axioms Found.Pnp3260.lenE
#print axioms Found.Pnp3260.allBE
#print axioms Found.Pnp3260.rsfp_pad
