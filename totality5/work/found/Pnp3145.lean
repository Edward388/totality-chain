/-
  T330 piece 3145. found/Pnp3145 -- chain 3, step C3-7 s4 (TLA9f-16j, route R2): the coefficient and the coefficient
  vector of the seed field as TL terms. coefT x y ng p d E i = idxT (trcT (qmulT y (powT qoneT x ... i)) ... E) ... p,
  so den_coefT = coefN of Pnp3144. vecT runs n rounds of acc := acc ++ [coefT (i + k)] with the outer terms moved under
  the loop by renaming (den_wk1 of Pnp2987); the list built that way is vecN i n (vec_snoc), so den_vecT = vecN, and
  with vl_vecA this is window 4's coefficient vector vecA.
    * coefT, den_coefT, vec_snoc, w2, den_w2, vecT, vec_run, den_vecT.
  CIC dependence: none.
-/
import found.Pnp3144
namespace Found.Pnp3145
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (addT den_add)
open Found.Pnp2987 (ren wk1 den_wk1)
open Found.Pnp2989 (appT den_app)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3136 (qmulT den_qmulT)
open Found.Pnp3138 (powT den_powT)
open Found.Pnp3141 (qoneT den_qoneT trcT den_trcT)
open Found.Pnp3143 (idxT den_idxT)
open Found.Pnp3144 (coefN vecN)

section
variable {G : List Ty}

abbrev LN : Ty := .list .nat

/-- the coefficient as a TL term. -/
def coefT (x y ng : Tm G LN) (p d E i : Tm G .nat) : Tm G .nat :=
  idxT (trcT (qmulT y (powT (qoneT ng p d) x ng p d i) ng p d) ng p d E) ng p d p

/-- **the meaning of coefT.** -/
theorem den_coefT (q g0 : Nat) (g : List Nat) (x y ng : Tm G LN) (p d E i : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1) :
    den (coefT x y ng p d E i) r = coefN q (g0 :: g) (den E r) (den x r) (den y r) (den i r) := by
  unfold coefT
  rw [den_idxT q g0 g _ ng p d p r hp hng hd, den_trcT q g0 g _ ng p d E r hp hng hd,
    den_qmulT q g0 g y _ ng p d r hp hng hd, den_powT q g0 g _ x ng p d i r hp hng hd,
    den_qoneT q g0 g ng p d r hp hng hd, hp]
  rfl

/-- move a term under a natrec body. -/
def w2 {t : Ty} (a : Tm G t) : Tm (LN :: .nat :: G) t := ren (ren a (wk1 .nat)) (wk1 LN)

theorem den_w2 {t : Ty} (a : Tm G t) (r : Env G) (k : Nat) (acc : List Nat) :
    den (w2 a) (Env.cons (t := LN) acc (Env.cons (t := .nat) k r)) = den a r :=
  (den_wk1 LN (ren a (wk1 .nat)) (Env.cons (t := .nat) k r) acc).trans (den_wk1 .nat a r k)

/-- the coefficient vector as a TL term. -/
def vecT (x y ng : Tm G LN) (p d E i n : Tm G .nat) : Tm G LN :=
  .natrec n .nil (appT (.var .z) (.cons (coefT (w2 x) (w2 y) (w2 ng) (w2 p) (w2 d) (w2 E) (addT (w2 i) (.var (.s .z)))) .nil))

end

theorem vec_snoc (q : Nat) (g : List Nat) (E : Nat) (xv yv : List Nat) : forall (n i : Nat),
    vecN q g E xv yv i n ++ [coefN q g E xv yv (i + n)] = vecN q g E xv yv i (n + 1)
  | 0, _ => rfl
  | n + 1, i => by
    show coefN q g E xv yv i :: (vecN q g E xv yv (i + 1) n ++ [coefN q g E xv yv (i + (n + 1))]) =
      coefN q g E xv yv i :: vecN q g E xv yv (i + 1) (n + 1)
    rw [<- vec_snoc q g E xv yv n (i + 1), Nat.succ_add i n]
    rfl

section
variable {G : List Ty}

theorem vec_run (q g0 : Nat) (g : List Nat) (x y ng : Tm G LN) (p d E i : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1) :
    forall n : Nat, nrec ([] : List Nat) (fun k acc => den (G := LN :: .nat :: G)
      (appT (.var .z) (.cons (coefT (w2 x) (w2 y) (w2 ng) (w2 p) (w2 d) (w2 E) (addT (w2 i) (.var (.s .z)))) .nil))
      (Env.cons acc (Env.cons k r))) n = vecN q (g0 :: g) (den E r) (den x r) (den y r) (den i r) n
  | 0 => rfl
  | n + 1 => by
    refine (congrArg (fun s : List Nat => den (G := LN :: .nat :: G)
      (appT (.var .z) (.cons (coefT (w2 x) (w2 y) (w2 ng) (w2 p) (w2 d) (w2 E) (addT (w2 i) (.var (.s .z)))) .nil))
      (Env.cons (t := LN) s (Env.cons (t := .nat) n r))) (vec_run q g0 g x y ng p d E i r hp hng hd n)).trans ?_
    rw [den_app]
    have hc := den_coefT (G := LN :: .nat :: G) q g0 g (w2 x) (w2 y) (w2 ng) (w2 p) (w2 d) (w2 E) (addT (w2 i) (.var (.s .z)))
      (Env.cons (t := LN) (vecN q (g0 :: g) (den E r) (den x r) (den y r) (den i r) n) (Env.cons (t := .nat) n r))
      ((den_w2 p r n _).trans hp) ((den_w2 ng r n _).trans hng) ((den_w2 d r n _).trans hd)
    rw [den_w2, den_w2, den_w2, den_add, den_w2] at hc
    show List.append (vecN q (g0 :: g) (den E r) (den x r) (den y r) (den i r) n)
      [den (G := LN :: .nat :: G) (coefT (w2 x) (w2 y) (w2 ng) (w2 p) (w2 d) (w2 E) (addT (w2 i) (.var (.s .z))))
        (Env.cons (t := LN) (vecN q (g0 :: g) (den E r) (den x r) (den y r) (den i r) n) (Env.cons (t := .nat) n r))] = _
    rw [hc]
    exact vec_snoc q (g0 :: g) (den E r) (den x r) (den y r) n (den i r)

/-- **the meaning of vecT.** -/
theorem den_vecT (q g0 : Nat) (g : List Nat) (x y ng : Tm G LN) (p d E i n : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1) :
    den (vecT x y ng p d E i n) r = vecN q (g0 :: g) (den E r) (den x r) (den y r) (den i r) (den n r) :=
  vec_run q g0 g x y ng p d E i r hp hng hd (den n r)

end

end Found.Pnp3145

#print axioms Found.Pnp3145.den_coefT
#print axioms Found.Pnp3145.den_w2
#print axioms Found.Pnp3145.vec_snoc
#print axioms Found.Pnp3145.vec_run
#print axioms Found.Pnp3145.den_vecT
