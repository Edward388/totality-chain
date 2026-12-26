/-
  T330 piece 3152. found/Pnp3152 -- chain 3, step C3-7 s4 (TLA9f-16n, route R2): the seed field element list and
  window 4's whole seed list on value lists as TL terms. qvT trims, reduces and trims a vector (den_qvT = qvN, Pnp3148);
  elsT maps qvT over all vectors of length n (vecsT, Pnp3128), so its value is the element value list of Pnp3148
  (den_elsT). seedT maps the coefficient vector term vecT (Pnp3145) over every pair of a tuple and over all tuples of
  pairs (mapGT, tupGT, prodGT of Pnp3150); its value is seedN (den_seedT), the value list of window 4's seedG
  (vl_seedG, Pnp3146).
    * w1, den_w1, qvT, den_qvT, elsT, den_elsT, w3, den_w3, seedT, den_seedT.
  CIC dependence: none.
-/
import found.Pnp3150
import found.Pnp3148
import found.Pnp3145
import found.Pnp3128
namespace Found.Pnp3152
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (ren wk1 den_wk1)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3124 (remT rem_divT)
open Found.Pnp3136 (trimT den_trimT)
open Found.Pnp3145 (vecT den_vecT)
open Found.Pnp3150 (mapGT den_mapGT tupGT den_tupGT prodGT den_prodGT)
open LibAccFqRounds (mapL tupL prodL)

abbrev LN : Ty := .list .nat
abbrev LLN : Ty := .list (.list .nat)
abbrev PR : Ty := .prod LN LN

variable {G : List Ty}

/-- weaken by one entry. -/
def w1 {a t : Ty} (x : Tm G t) : Tm (a :: G) t := ren x (wk1 a)

theorem den_w1 {a t : Ty} (x : Tm G t) (r : Env G) (v : Ty.D a) : den (w1 (a := a) x) (Env.cons v r) = den x r :=
  den_wk1 a x r v

/-- the reduced class of a vector, as a TL term. -/
def qvT (v ng : Tm G LN) (p d : Tm G .nat) : Tm G LN := trimT (remT (trimT v) ng p d)

theorem den_qvT (q g0 : Nat) (g : List Nat) (v ng : Tm G LN) (p d : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1) :
    den (qvT v ng p d) r = Found.Pnp3148.qvN q (g0 :: g) (den v r) := by
  unfold qvT
  rw [den_trimT, rem_divT q g0 g _ ng p d r hp hng hd, den_trimT]
  rfl

/-- the element value list of the seed field: qvN of all vectors of length n. -/
def elsT (E ng : Tm G LN) (p d n : Tm G .nat) : Tm G LLN :=
  mapGT (qvT (.var .z) (w1 ng) (w1 p) (w1 d)) (Found.Pnp3128.vecsT E n)

theorem den_elsT (q g0 : Nat) (g : List Nat) (E ng : Tm G LN) (p d n : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1) :
    den (elsT E ng p d n) r = mapL (Found.Pnp3148.qvN q (g0 :: g)) (LibAccQElems.vecs (den E r) (den n r)) := by
  unfold elsT
  rw [den_mapGT, Found.Pnp3128.den_vecsT]
  exact Found.Pnp3146.map_congr _ _ (fun v => den_qvT q g0 g _ _ _ _ (Env.cons (t := LN) v r)
    ((den_w1 p r v).trans hp) ((den_w1 ng r v).trans hng) ((den_w1 d r v).trans hd)) _

/-- weaken past the two map bodies. -/
def w3 {t : Ty} (x : Tm G t) : Tm (PR :: .list PR :: G) t := ren (ren x (wk1 (.list PR))) (wk1 PR)

theorem den_w3 {t : Ty} (x : Tm G t) (r : Env G) (u : List (Ty.D PR)) (pr : Ty.D PR) :
    den (w3 x) (Env.cons (t := PR) pr (Env.cons (t := .list PR) u r)) = den x r :=
  (den_wk1 PR (ren x (wk1 (.list PR))) (Env.cons (t := .list PR) u r) pr).trans (den_wk1 (.list PR) x r u)

/-- **window 4's seed list on value lists, as a TL term.** -/
def seedT (ng : Tm G LN) (els' : Tm G LLN) (p d E n t : Tm G .nat) : Tm G (.list LLN) :=
  mapGT (mapGT (vecT (.fst (.var .z)) (.snd (.var .z)) (w3 ng) (w3 p) (w3 d) (w3 E) .zero (w3 n)) (.var .z))
    (tupGT (prodGT els' els') t)

theorem den_seedT (q g0 : Nat) (g : List Nat) (ng : Tm G LN) (els' : Tm G LLN) (p d E n t : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1) :
    den (seedT ng els' p d E n t) r =
      Found.Pnp3146.seedN q (g0 :: g) (den E r) (den n r) (den els' r) (den t r) := by
  unfold seedT
  rw [den_mapGT, den_tupGT, den_prodGT]
  exact Found.Pnp3146.map_congr _ _ (fun u => by
    rw [den_mapGT]
    exact Found.Pnp3146.map_congr _ _ (fun pr => by
      rw [den_vecT q g0 g _ _ _ _ _ _ _ _ _ ((den_w3 p r u pr).trans hp) ((den_w3 ng r u pr).trans hng)
        ((den_w3 d r u pr).trans hd)]
      exact (congrArg (fun e => Found.Pnp3144.vecN q (g0 :: g) e pr.1 pr.2 0
          (den (w3 n) (Env.cons (t := PR) pr (Env.cons (t := .list PR) u r)))) (den_w3 E r u pr)).trans
        (congrArg (fun k => Found.Pnp3144.vecN q (g0 :: g) (den E r) pr.1 pr.2 0 k) (den_w3 n r u pr))) _) _

end Found.Pnp3152

#print axioms Found.Pnp3152.den_w1
#print axioms Found.Pnp3152.den_qvT
#print axioms Found.Pnp3152.den_elsT
#print axioms Found.Pnp3152.den_w3
#print axioms Found.Pnp3152.den_seedT
