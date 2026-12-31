/-
  T330 piece 3220. found/Pnp3220 -- chain 3, step C3-7 s4 (TLA9f-18p-2): the seed table on its own element list. The
  element list elsT E' ng p d n' (Pnp3152) has value mapL qvN (vecs E' n'), whose entries are reduced and at most
  |g|+1 long (bd_els) and whose length is |E'|^n' (len_els). So the seed table seedT ng (elsT E' ng p d n') p d E n t
  satisfies the value bound at the joint width WT (Pnp3218) from the element-list hypotheses alone (vb_seedEls), and its
  value is window 4's seedN on that element list (den_seedEls).
    * mem_mapL, bd_els, len_els, vb_seedEls, den_seedEls.
  CIC dependence: none.
-/
import found.Pnp3218
import found.Pnp3216
namespace Found.Pnp3220
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3148 (qvN)
open Found.Pnp3152 (seedT elsT den_elsT den_seedT)
open Found.Pnp3204 (Bd)
open Found.Pnp3218 (WT vb_elsW vb_seedWT)
open LibAccFqRounds (mapL)
open LibAccQElems (vecs)

theorem mem_mapL {A B : Type} (f : A -> B) (b : B) : forall l : List A, List.Mem b (mapL f l) ->
    Exists (fun a => List.Mem a l /\ f a = b)
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h' =>
      match mem_mapL f b l h' with
      | ⟨a', ha', he⟩ => exact ⟨a', List.Mem.tail _ ha', he⟩

/-- **the element list is reduced and short.** -/
theorem bd_els (q g0 : Nat) (g : List Nat) (V : List (List Nat)) : Bd q (g.length + 1) (mapL (qvN q (g0 :: g)) V) :=
  fun x hx => match mem_mapL _ x V hx with
    | ⟨v, _, he⟩ => he ▸ ⟨Found.Pnp3203.allB_qvN q g0 g v, Found.Pnp3203.len_qvN q g0 g v⟩

theorem len_els (q g0 : Nat) (g E : List Nat) (n : Nat) :
    (mapL (qvN q (g0 :: g)) (vecs E n)).length = Nat.pow E.length n :=
  (Found.Pnp3204.len_mapL2 _ _).trans (Found.Pnp3202.len_vecs2 E n)

/-- **the seed table on its own element list at the joint width.** -/
theorem vb_seedEls {G : List Ty} (q g0 M N B T K : Nat) (g : List Nat) (hNM : N <= M)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hN2 : g.length + 1 + (g.length + 1) + 1 <= N) (hDB : g.length + 1 <= B)
    (hDN : g.length + 1 + 1 <= N)
    (ng E' : Tm G (.list .nat)) (p d n' E n t : Tm G .nat) (r : Env G)
    (vng : VB (WT M N B T K) ng r) (vE' : VB (WT M N B T K) E' r) (vn' : VB (WT M N B T K) n' r)
    (vp : VB (WT M N B T K) p r) (vd : VB (WT M N B T K) d r) (vE : VB (WT M N B T K) E r)
    (vn : VB (WT M N B T K) n r) (vt : VB (WT M N B T K) t r)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1)
    (hgB : allB q (den ng r)) (hgN : (den ng r).length <= N)
    (hEB : allB q (den E' r)) (hE1 : 1 <= (den E' r).length) (hEN : (den E' r).length <= B)
    (hnB' : Nat.le (den n' r) B) (hnN' : Nat.le (den n' r) N) (hEK : Nat.le (Nat.pow (den E' r).length (den n' r)) K)
    (hX1 : 1 <= Nat.pow (den E' r).length (den n' r))
    (hXX : Nat.le (Nat.mul (Nat.pow (den E' r).length (den n' r)) (Nat.pow (den E' r).length (den n' r))) K)
    (hK : Nat.le (Nat.pow (Nat.mul (Nat.pow (den E' r).length (den n' r)) (Nat.pow (den E' r).length (den n' r))) (den t r)) K)
    (htT : Nat.le (den t r) T) (hnM : Nat.le (den n r) M) (hnN : Nat.le (den n r) N) (hnB : Nat.le (den n r) B) :
    VB (WT M N B T K) (seedT ng (elsT E' ng p d n') p d E n t) r := by
  have hv := den_elsT q g0 g E' ng p d n' r hp hng hd
  have hl : (den (elsT E' ng p d n') r).length = Nat.pow (den E' r).length (den n' r) := by
    rw [hv]; exact len_els q g0 g (den E' r) (den n' r)
  refine vb_seedWT q g0 M N B T K g hNM hAA hq2 hq1 hDM hN2 hDB ng (elsT E' ng p d n') p d E n t r vng
    (vb_elsW q g0 M N B T K g hAA hq2 hq1 hDN hDB E' ng p d n' r vE' vng vp vd vn' hp hng hd hgB hgN hEB hE1 hEN
      hnB' hnN' hEK) vp vd vE vn vt hp hng hd ?_ ?_ ?_ ?_ htT hnM hnN hnB
  · rw [hv]; exact bd_els q g0 g _
  · rw [hl]; exact hX1
  · rw [hl]; exact hXX
  · rw [hl]; exact hK

/-- **its value is seedN on the element list.** -/
theorem den_seedEls {G : List Ty} (q g0 : Nat) (g : List Nat) (ng E' : Tm G (.list .nat)) (p d n' E n t : Tm G .nat)
    (r : Env G) (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g)))
    (hd : den d r = g.length + 1) :
    den (seedT ng (elsT E' ng p d n') p d E n t) r =
      Found.Pnp3146.seedN q (g0 :: g) (den E r) (den n r) (mapL (qvN q (g0 :: g)) (vecs (den E' r) (den n' r)))
        (den t r) := by
  rw [den_seedT q g0 g ng (elsT E' ng p d n') p d E n t r hp hng hd, den_elsT q g0 g E' ng p d n' r hp hng hd]

end Found.Pnp3220

#print axioms Found.Pnp3220.mem_mapL
#print axioms Found.Pnp3220.bd_els
#print axioms Found.Pnp3220.len_els
#print axioms Found.Pnp3220.vb_seedEls
#print axioms Found.Pnp3220.den_seedEls
