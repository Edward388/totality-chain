/-
  T330 piece 599. found/Pnp599 -- the counts on a leaf of the IMP-style tree are counts of the
  renamed next-level circuit, and the counts of one star set add up to the whole count (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3, the #SAT algorithm on
  partial cubes).

  If P depends only on the variables below n, the completion count over the first m <= n variables
  is the same for two restrictions that agree below n (cmp_agree). The completion count of the
  empty restriction is the number of bit lists satisfying P (cmp_empty, by Pnp517.cmp_get). If the
  leaf terms of f are below n and g has the value of f at extV V c for V = vecFrom sigma 0 n, the
  count of g on the stars of V is the completion count of f at sigma (leaf_bridge; Pnp480.cnt_ext,
  Pnp482.toF_extL). For a star set u of UM l d, the completion counts of the 2^d restrictions
  fill u bs add up to the count of the empty restriction (split_fill; Pnp478.part_sum with
  Pnp476.bsOf).
    * upd_agree, ext_agree, cmp_agree, andc, cmp_empty, evC_below, leaf_bridge, fill_len, split_fill.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp598
import found.Pnp596
import found.Pnp517
import found.Pnp477

namespace Found.Pnp599

open Found.Pnp327 (upd)
open Found.Pnp329 (Cons ext)
open Found.Pnp335 (Resp cmp b2n cmp_some cmp_none cmp_congr)
open Found.Pnp365 (get vecFrom len_vec trunc)
open Found.Pnp366 (stars)
open Found.Pnp369 (VK vk_sound)
open Found.Pnp383 (LC evC)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp389 (evC_congr)
open Found.Pnp391 (InS)
open Found.Pnp393 (extV)
open Found.Pnp439 (BL)
open Found.Pnp448 (DistL)
open Found.Pnp471 (UM fill um_nf fill_vk)
open Found.Pnp472 (bl_len bl_dist)
open Found.Pnp476 (bsOf cons_bsOf bsOf_unique)
open Found.Pnp477 (bsOf_mem)
open Found.Pnp478 (cntB sumL part_sum)
open Found.Pnp480 (cnt_congr consB cnt_ext extL)
open Found.Pnp481 (toF cons_of_consB consB_of_cons)
open Found.Pnp482 (toF_extL)
open Found.Pnp506 (resp_evC)
open Found.Pnp517 (cmp_get)
open Found.Pnp598 (get_vecN)

theorem upd_agree (s s' : Nat -> Option Bool) (m : Nat) (b : Bool) (n : Nat)
    (h : forall w, w < n -> s w = s' w) : forall w, w < n -> upd s m b w = upd s' m b w := fun w hw => by
  show (match Nat.beq w m with | true => some b | false => s w) =
    (match Nat.beq w m with | true => some b | false => s' w)
  cases Nat.beq w m with
  | true => rfl
  | false => exact h w hw

theorem ext_agree (s s' : Nat -> Option Bool) (n : Nat) (h : forall w, w < n -> s w = s' w) :
    forall w, w < n -> ext s w = ext s' w := fun w hw => by
  show (match s w with | some b => b | none => false) = (match s' w with | some b => b | none => false)
  rw [h w hw]

/-- Restrictions that agree below n have the same counts, when P looks only below n. -/
theorem cmp_agree (P : (Nat -> Bool) -> Bool) (n : Nat)
    (hP : forall a a', (forall w, w < n -> a w = a' w) -> P a = P a') :
    forall m, m <= n -> forall s s' : Nat -> Option Bool, (forall w, w < n -> s w = s' w) -> cmp P m s = cmp P m s'
  | 0, _, s, s', h => congrArg b2n (hP _ _ (ext_agree s s' n h))
  | m + 1, hm, s, s', h => by
    have hm' : m < n := hm
    have e := h m hm'
    cases es : s m with
    | some b =>
      have es' : s' m = some b := by rw [← e]; exact es
      rw [cmp_some P m s b es, cmp_some P m s' b es']
      exact cmp_agree P n hP m (Nat.le_of_lt hm') s s' h
    | none =>
      have es' : s' m = none := by rw [← e]; exact es
      rw [cmp_none P m s es, cmp_none P m s' es',
        cmp_agree P n hP m (Nat.le_of_lt hm') _ _ (upd_agree s s' m true n h),
        cmp_agree P n hP m (Nat.le_of_lt hm') _ _ (upd_agree s s' m false n h)]

theorem andc : forall a b : Bool, (a && b) = (b && a)
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

/-- The count of the empty restriction is the number of satisfying bit lists. -/
theorem cmp_empty (P : (Nat -> Bool) -> Bool) (hP : Resp P) (m : Nat) :
    cmp P m (fun _ => none) = cntB (fun as => P (toF as)) (BL m) := by
  have h := cmp_get P hP (vecFrom (fun _ => none) 0 m)
  rw [len_vec] at h
  rw [cmp_congr P hP m (get (vecFrom (fun _ => none) 0 m)) (fun _ => none)
    (trunc (fun _ => none) m (fun _ _ => rfl))] at h
  rw [← h]
  refine cnt_congr _ _ (BL m) (fun as has => ?_)
  have hc : consB (vecFrom (fun _ => none) 0 m) as = true := by
    refine consB_of_cons _ as (by rw [len_vec]; exact bl_len m as has) (fun w b hw => ?_)
    rw [trunc (fun _ => none) m (fun _ _ => rfl) w] at hw
    cases hw
  rw [hc]
  rfl

theorem evC_below (f : LC) (n : Nat) (hS : AllT (InS (fun x => x < n)) f) :
    forall a a' : Nat -> Bool, (forall w, w < n -> a w = a' w) -> evC a f = evC a' f :=
  fun a a' h => evC_congr a a' f (fun D hD u hu x hx => h x (hS D hD u hu x hx))

/-- The count of the renamed circuit on the stars is the completion count at the leaf. -/
theorem leaf_bridge (f g : LC) (n : Nat) (hS : AllT (InS (fun x => x < n)) f) (sigma : Nat -> Option Bool)
    (hg : forall c, evC c g = evC (extV (vecFrom sigma 0 n) c) f) :
    cmp (fun a => evC a g) (stars (vecFrom sigma 0 n)) (fun _ => none) = cmp (fun a => evC a f) n sigma := by
  rw [cmp_empty _ (resp_evC g)]
  have e1 : cntB (fun cs => evC (toF cs) g) (BL (stars (vecFrom sigma 0 n))) =
      cntB (fun cs => evC (toF (extL (vecFrom sigma 0 n) cs)) f) (BL (stars (vecFrom sigma 0 n))) := by
    refine cnt_congr _ _ _ (fun cs _ => ?_)
    rw [hg]
    refine evC_below f n hS _ _ (fun w hw => ?_)
    exact (toF_extL (vecFrom sigma 0 n) cs w (by rw [len_vec]; exact hw)).symm
  have e2 : cntB (fun as => consB (vecFrom sigma 0 n) as && evC (toF as) f) (BL (vecFrom sigma 0 n).length) =
      cntB (fun cs => evC (toF (extL (vecFrom sigma 0 n) cs)) f) (BL (stars (vecFrom sigma 0 n))) :=
    cnt_ext (vecFrom sigma 0 n) (fun as => evC (toF as) f)
  have e3 : cntB (fun as => consB (vecFrom sigma 0 n) as && evC (toF as) f) (BL (vecFrom sigma 0 n).length) =
      cmp (fun a => evC a f) (vecFrom sigma 0 n).length (get (vecFrom sigma 0 n)) :=
    cmp_get (fun a => evC a f) (resp_evC f) (vecFrom sigma 0 n)
  rw [e1, ← e2, e3, len_vec]
  exact cmp_agree _ n (evC_below f n hS) n (Nat.le_refl n) _ _ (fun w hw => get_vecN sigma n w hw)

theorem fill_len (l d : Nat) (u bs : List Bool) (hu : u ∈ UM l d) (hb : bs ∈ BL d) :
    (fill u bs).length = l + d :=
  (vk_sound (l + d) l _ (fill_vk l d u bs hu (bl_len d bs hb))).1

/-- The counts of the restrictions of one star set add up to the whole count. -/
theorem split_fill (P : (Nat -> Bool) -> Bool) (hP : Resp P) (l d : Nat) (u : List Bool) (hu : u ∈ UM l d) :
    sumL (fun bs => cmp P (l + d) (get (fill u bs))) (BL d) = cmp P (l + d) (fun _ => none) := by
  rw [cmp_empty P hP]
  have hp := part_sum (fun as => P (toF as)) (fun bs as => consB (fill u bs) as) (BL d) (bl_dist d) (BL (l + d))
    (fun a ha _ => ⟨bsOf u 0 (toF a), bsOf_mem l d u hu (toF a),
      consB_of_cons _ a (by rw [fill_len l d u _ hu (bsOf_mem l d u hu (toF a))]; exact bl_len (l + d) a ha)
        (cons_bsOf (toF a) u)⟩)
    (fun a _ _ x y hx hy hrx hry => by
      have ex := bsOf_unique (toF a) u x (by rw [um_nf l d u hu]; exact bl_len d x hx) (cons_of_consB _ a hrx)
      have ey := bsOf_unique (toF a) u y (by rw [um_nf l d u hu]; exact bl_len d y hy) (cons_of_consB _ a hry)
      rw [ex, ey])
  rw [← hp]
  refine Found.Pnp485.sum_congr _ _ (BL d) (fun bs hb => ?_)
  have h := cmp_get P hP (fill u bs)
  rw [fill_len l d u bs hu hb] at h
  rw [← h]
  exact cnt_congr _ _ _ (fun as _ => andc _ _)

end Found.Pnp599

#print axioms Found.Pnp599.upd_agree
#print axioms Found.Pnp599.ext_agree
#print axioms Found.Pnp599.cmp_agree
#print axioms Found.Pnp599.andc
#print axioms Found.Pnp599.cmp_empty
#print axioms Found.Pnp599.evC_below
#print axioms Found.Pnp599.leaf_bridge
#print axioms Found.Pnp599.fill_len
#print axioms Found.Pnp599.split_fill
