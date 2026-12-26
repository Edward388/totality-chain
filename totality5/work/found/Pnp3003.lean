/-
  T330 piece 3003. found/Pnp3003 -- cell 3, step C3-7 (s3, TL6f): value bounds (VB) for append and length.
  The code of a suffix is no longer than the code of the list (enc_r), so every accumulator met while appending a to b
  has a code no longer than that of a ++ b (app_inv, vb_app). The length accumulators stay at most |a| (len_inv, vb_len).
    * app_inv, len_inv, vb_app, vb_len.
  CIC dependence: none.
-/
import found.Pnp3002
import found.Pnp2989
namespace Found.Pnp3003
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2963 (V)
open Found.Pnp2989
open Found.Pnp2999 (cvN_le)
open Found.Pnp3001 (VB enc_l' enc_r')
open Found.Pnp3002 (nb)

theorem app_inv {A : Type} (f : A -> V) (b : List A) (W : Nat) : forall u : List A, (cV (vcL f (u ++ b))).length <= W ->
    lrec True (fun x tl q => q /\ ((cV (vcL f (x :: lrec b (fun x _ acc => x :: acc) tl))).length <= W /\
      (cV (f x)).length <= W /\ (cV (vcL f (lrec b (fun x _ acc => x :: acc) tl))).length <= W)) u
  | [], _ => True.intro
  | x :: tl, h => by
    have ht : (cV (vcL f (tl ++ b))).length <= W := Nat.le_trans (enc_r' _ _) h
    refine ⟨app_inv f b W tl ht, ?_⟩
    rw [lrec_app]
    exact ⟨h, Nat.le_trans (enc_l' _ _) h, ht⟩

theorem len_inv {A : Type} (W : Nat) : forall u : List A, 6 * u.length + 2 <= W ->
    lrec True (fun _ tl q => q /\ ((cV (vcN (Nat.succ (lrec 0 (fun _ _ acc => Nat.succ acc) tl)))).length <= W /\
      (cV (vcN (lrec 0 (fun _ _ acc => Nat.succ acc) tl))).length <= W)) u
  | [], _ => True.intro
  | _ :: tl, h => by
    have ht : 6 * tl.length + 2 <= W :=
      Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_succ _)) 2) h
    refine ⟨len_inv W tl ht, ?_⟩
    rw [lrec_len]
    exact ⟨Nat.le_trans (cvN_le _ _ (Nat.le_refl _)) h, Nat.le_trans (cvN_le _ _ (Nat.le_refl _)) ht⟩

section
variable {G : List Ty} {t : Ty} (W : Nat)

theorem vb_app (a b : Tm G (.list t)) (r : Env G) (ha : VB W a r) (hb : VB W b r)
    (hs : (cV (vcL (vc t) (List.append (den a r) (den b r)))).length <= W) : VB W (appT a b) r := by
  refine ⟨?_, ha, hb, app_inv (vc t) (den b r) W (den a r) hs⟩
  show (cV (vcL (vc t) (den (appT a b) r))).length <= W
  rw [den_app]; exact hs

theorem vb_len (a : Tm G (.list t)) (r : Env G) (ha : VB W a r) (hs : 6 * (den a r).length + 2 <= W) :
    VB W (lenT a) r := by
  refine ⟨?_, ha, Nat.le_trans (cvN_le 0 _ (Nat.zero_le _)) hs, len_inv W (den a r) hs⟩
  show (cV (vcN (den (lenT a) r))).length <= W
  rw [den_len]; exact Nat.le_trans (cvN_le _ _ (Nat.le_refl _)) hs

end
end Found.Pnp3003

#print axioms Found.Pnp3003.app_inv
#print axioms Found.Pnp3003.len_inv
#print axioms Found.Pnp3003.vb_app
#print axioms Found.Pnp3003.vb_len
