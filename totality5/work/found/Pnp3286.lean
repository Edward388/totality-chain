/-
  T330 piece 3286. found/Pnp3286 -- chain 3, step C3-7 s4 (18t-7c-5): the seed table function for every prime. Since
  FP outputs the code of den frontT r (FP_enc) and decC inverts the code of a value (decC_ok), the seed list of the
  prime q + 1 is FsQ e B t q = den frontT (envQ q e B t), and for every q >= 1 with q + 1 prime it meets
  SeedOK e B t (FsQ e B t q) q (fsQ_ok, from front_seedOKQ of Pnp3276 with a pad of length padNeed). Hence for any prime
  list P (in particular kd :: qsUp ps R) FsQ e B t is a seed table meeting the seed hypothesis hFs of ff_consts
  (hFs_Q).
    * FsQ, val_inj, fsQ_ok, hFs_Q.
  CIC dependence: none.
-/
import found.Pnp3276
import found.Pnp3076
namespace Found.Pnp3286
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3240 (frontT)
open Found.Pnp3259 (EW)
open Found.Pnp3260 (padNeed)
open Found.Pnp3262 (FP FP_enc)
open Found.Pnp3276 (envQ front_seedOKQ)

/-- the seed list of the prime q + 1. -/
def FsQ (e B t q : Nat) : List (List (List Nat)) := den frontT (envQ q e B t)

theorem val_inj (t : Ty) (a b : Ty.D t) (h : cV (vc t a) = cV (vc t b)) : a = b := by
  have ha := Found.Pnp3076.decC_ok t a
  rw [h, Found.Pnp3076.decC_ok] at ha
  exact ha.symm

/-- **the seed list of every prime meets SeedOK.** -/
theorem fsQ_ok (e B t q : Nat) (hq : 1 <= q /\ LibZp.Prime1 q) : LibAccMixedSeeds.SeedOK e B t (FsQ e B t q) q := by
  have hX : Nat.le (q + 1) (q + 1 + (e + 1 + (B + t))) := Nat.le_add_right _ _
  have h2 : Nat.le (e + 1) (q + 1 + (e + 1 + (B + t))) := Nat.le_trans (Nat.le_add_right (e + 1) (B + t)) (Nat.le_add_left _ _)
  have h4 : Nat.le B (q + 1 + (e + 1 + (B + t))) :=
    Nat.le_trans (Nat.le_add_right B t) (Nat.le_trans (Nat.le_add_left _ (e + 1)) (Nat.le_add_left _ _))
  have h5 : Nat.le t (q + 1 + (e + 1 + (B + t))) :=
    Nat.le_trans (Nat.le_add_left t B) (Nat.le_trans (Nat.le_add_left _ (e + 1)) (Nat.le_add_left _ _))
  have hN1 : Nat.le (q + 1) (q + 1 + (e + 1)) := Nat.le_add_right _ _
  have hN2 : Nat.le (e + 1) (q + 1 + (e + 1)) := Nat.le_add_left _ _
  have hpad : Nat.le (padNeed (q + 1) (e + 1) t (EW (q + 1 + (e + 1 + (B + t))) (q + 1 + (e + 1))))
      (tr (padNeed (q + 1) (e + 1) t (EW (q + 1 + (e + 1 + (B + t))) (q + 1 + (e + 1))))).length := by
    rw [tr_len]; exact Nat.le_refl _
  have ⟨_, V, hV, hS⟩ := front_seedOKQ q e B t _ _ _ hq hX h2 h4 h5 hN1 hN2 hpad
  rw [FP_enc] at hV
  have hE : FsQ e B t q = V := val_inj (.list (.list (.list .nat))) _ _ hV
  rw [hE]
  exact hS

/-- **FsQ meets the seed hypothesis of ff_consts on every prime list.** -/
theorem hFs_Q (P : List Nat) (hP : forall q, LibAccMixedSeeds.MemN q P -> 1 <= q /\ LibZp.Prime1 q) (e B t : Nat) :
    forall q, LibAccMixedSeeds.MemN q P -> LibAccMixedSeeds.SeedOK e B t (FsQ e B t q) q :=
  fun q hq => fsQ_ok e B t q (hP q hq)

end Found.Pnp3286

#print axioms Found.Pnp3286.val_inj
#print axioms Found.Pnp3286.fsQ_ok
#print axioms Found.Pnp3286.hFs_Q
