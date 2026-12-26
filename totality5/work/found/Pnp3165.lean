/-
  T330 piece 3165. found/Pnp3165 -- chain 3, step C3-7 s4 (TLA9f-16t, route R2): the value bounds of head, tail, last
  and init. The head of a list (or the default d for the empty list) codes in at most the larger of the codes of d
  and the list (lc_hd), the tail in at most the code of the list (lc_tl), so hdT and tlT satisfy the value bound
  whenever their arguments do (vb_hd, vb_tl), and so do lastT and initT (vb_lastT, vb_initT). Entry bounds: the last
  entry and the entries of init are bounded by a bound of the entries (last_le, allB_initS), and init is not longer
  than the list (len_initS).
    * lc_hd, lc_tl, vb_hd, vb_tl, vb_lastT, vb_initT, last_le, allB_initS, len_initS.
  CIC dependence: none.
-/
import found.Pnp3059
import found.Pnp3155
namespace Found.Pnp3165
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (revT hdT tlT revS den_rev)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3004 (vb_rev)
open Found.Pnp3005 (allB len_revS allB_revS)
open Found.Pnp3059 (lastS initS lastT initT)
open Found.Pnp3154 (code_tail)
open Found.Pnp3155 (code_nil_le code_mem)

theorem lc_hd (t : Ty) (W : Nat) (d : Ty.D t) (l : List (Ty.D t)) (hd : (cV (vc t d)).length <= W)
    (hl : (cV (vc (.list t) l)).length <= W) : (cV (vc t (lcase d (fun x _ => x) l))).length <= W := by
  cases l with
  | nil => exact hd
  | cons x tl => exact Nat.le_trans (code_mem t (List.Mem.head tl)) hl

theorem lc_tl (t : Ty) (l : List (Ty.D t)) :
    (cV (vc (.list t) (lcase ([] : List (Ty.D t)) (fun _ tl => tl) l))).length <= (cV (vc (.list t) l)).length := by
  cases l with
  | nil => exact Nat.le_refl _
  | cons x tl => exact code_tail t x tl

section
variable {G : List Ty}

/-- **the head satisfies the value bound.** -/
theorem vb_hd {t : Ty} (W : Nat) (d : Tm G t) (a : Tm G (.list t)) (r : Env G) (hd : VB W d r) (ha : VB W a r) :
    VB W (hdT d a) r := by
  have hA := vb_res W a r ha
  refine ⟨lc_hd t W (den d r) (den a r) (vb_res W d r hd) hA, ha, hd, fun x tl e => ?_⟩
  show (cV (vc t x)).length <= W
  rw [← e] at hA
  exact Nat.le_trans (code_mem t (List.Mem.head tl)) hA

/-- **the tail satisfies the value bound.** -/
theorem vb_tl {t : Ty} (W : Nat) (a : Tm G (.list t)) (r : Env G) (ha : VB W a r) : VB W (tlT a) r := by
  have hA := vb_res W a r ha
  refine ⟨Nat.le_trans (lc_tl t (den a r)) hA, ha, Nat.le_trans (code_nil_le t (den a r)) hA, fun x tl e => ?_⟩
  show (cV (vc (.list t) tl)).length <= W
  rw [← e] at hA
  exact Nat.le_trans (code_tail t x tl) hA

theorem vb_lastT (W : Nat) (a : Tm G (.list .nat)) (r : Env G) (h0 : (cV (vc .nat (0 : Nat))).length <= W) (ha : VB W a r) :
    VB W (lastT a) r :=
  vb_hd W .zero (revT a) r h0 (vb_rev (W := W) a r ha)

theorem vb_initT (W : Nat) (a : Tm G (.list .nat)) (r : Env G) (ha : VB W a r) : VB W (initT a) r :=
  vb_rev (W := W) (tlT (revT a)) r (vb_tl W (revT a) r (vb_rev (W := W) a r ha))

end

theorem last_le (A : Nat) (a : List Nat) (h : allB A a) : lastS a <= A := by
  have hr := allB_revS A a h
  show lcase 0 (fun x _ => x) (revS a) <= A
  revert hr
  cases revS a with
  | nil => exact fun _ => Nat.zero_le A
  | cons x tl => exact fun hr => hr.1

theorem allB_initS (A : Nat) (a : List Nat) (h : allB A a) : allB A (initS a) := by
  have hr := allB_revS A a h
  show allB A (revS (lcase [] (fun _ tl => tl) (revS a)))
  apply allB_revS
  revert hr
  cases revS a with
  | nil => exact fun _ => True.intro
  | cons x tl => exact fun hr => hr.2

theorem len_initS (a : List Nat) : (initS a).length <= a.length := by
  show (revS (lcase [] (fun _ tl => tl) (revS a))).length <= a.length
  rw [len_revS, ← len_revS a]
  cases revS a with
  | nil => exact Nat.le_refl 0
  | cons x tl => exact Nat.le_succ _

end Found.Pnp3165

#print axioms Found.Pnp3165.lc_hd
#print axioms Found.Pnp3165.lc_tl
#print axioms Found.Pnp3165.vb_hd
#print axioms Found.Pnp3165.vb_tl
#print axioms Found.Pnp3165.vb_lastT
#print axioms Found.Pnp3165.vb_initT
#print axioms Found.Pnp3165.last_le
#print axioms Found.Pnp3165.allB_initS
#print axioms Found.Pnp3165.len_initS
