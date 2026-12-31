/-
  T330 piece 3199. found/Pnp3199 -- chain 3, step C3-7 s4 (TLA9f-18g, route R2): the value bound of vecT. Every entry of
  the coefficient vector vecN is an index search up to q + 1, so the vector has entries at most q + 1 and length n
  (allB_vecN, len_vecN). A term moved under the natrec body by w2 keeps its value bound (vb_w2, by vb_ren of Pnp3011).
  Each step appends one coefficient coefT … (i + j) (vb_coefT of Pnp3198, vb_add, vb_app), so vecT satisfies the value
  bound when i + n <= M and n <= N (vb_vecT).
    * allB_vecN, len_vecN, vb_w2, vb_vecT.
  CIC dependence: none.
-/
import found.Pnp3198
namespace Found.Pnp3199
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (addT)
open Found.Pnp2987 (ren wk1 agree_wk1)
open Found.Pnp2989 (appT)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb vb_add)
open Found.Pnp3003 (vb_app)
open Found.Pnp3005 (allB cL codeL allB_mono allB_app len_app1)
open Found.Pnp3006 (cP)
open Found.Pnp3011 (vb_ren)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3142 (idxN)
open Found.Pnp3144 (coefN vecN)
open Found.Pnp3145 (coefT vecT w2 den_w2 vec_run den_coefT)
open Found.Pnp3159 (le3)
open Found.Pnp3171 (cS)
open Found.Pnp3179 (cPP)
open Found.Pnp3188 (cSP c4)
open Found.Pnp3189 (leT leH)
open Found.Pnp3196 (cE)
open Found.Pnp3197 (cI idx_le)
open Found.Pnp3198 (vb_coefT)

theorem allB_vecN (q : Nat) (g : List Nat) (E : Nat) (xv yv : List Nat) : forall (n i : Nat), allB (q + 1) (vecN q g E xv yv i n)
  | 0, _ => True.intro
  | n + 1, i => ⟨idx_le q g _ (q + 1), allB_vecN q g E xv yv n (i + 1)⟩

theorem len_vecN (q : Nat) (g : List Nat) (E : Nat) (xv yv : List Nat) : forall (n i : Nat), (vecN q g E xv yv i n).length = n
  | 0, _ => rfl
  | n + 1, i => congrArg Nat.succ (len_vecN q g E xv yv n (i + 1))

section
variable {G : List Ty}

/-- terms moved under the natrec body keep their value bound. -/
theorem vb_w2 (W : Nat) {t : Ty} (a : Tm G t) (r : Env G) (k : Nat) (acc : List Nat) (h : VB W a r) :
    VB W (w2 a) (Env.cons (t := .list .nat) acc (Env.cons (t := .nat) k r)) :=
  vb_ren W (ren a (wk1 .nat)) (wk1 (.list .nat)) (Env.cons (t := .nat) k r) _ (agree_wk1 (.list .nat) _ acc)
    (vb_ren W a (wk1 .nat) r _ (agree_wk1 .nat r k) h)

/-- **the value bound of vecT.** -/
theorem vb_vecT (q g0 M N W : Nat) (g : List Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hSP : cSP M N <= W) (hcI : cI M N <= W) (hE : cE M N <= W) (hNM : N <= M)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hN2 : g.length + 1 + (g.length + 1) + 1 <= N)
    (x y ng : Tm G (.list .nat)) (p d E i n : Tm G .nat) (r : Env G)
    (vx : VB W x r) (vy : VB W y r) (vng : VB W ng r) (vp : VB W p r) (vd : VB W d r) (vE : VB W E r) (vi : VB W i r)
    (vn : VB W n r)
    (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hp : den p r = q + 1) (hd : den d r = g.length + 1)
    (hxB : allB q (den x r)) (hxN : (den x r).length <= g.length + 1)
    (hyB : allB q (den y r)) (hyN : (den y r).length <= g.length + 1)
    (hin : Nat.le (Nat.add (den i r) (den n r)) M) (hnN : Nat.le (den n r) N) :
    VB W (vecT x y ng p d E i n) r := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hP1M : q + 1 <= M := Nat.le_of_lt hq1
  have hL : cL M N <= W := Nat.le_trans (leH _ _) hSP
  have hcl : forall u : List Nat, allB M u -> u.length <= N -> (cV (vc (.list .nat) u)).length <= W := fun u hu hn =>
    Nat.le_trans (codeL M N u hu hn) hL
  have h1N : 1 <= N := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hN2
  have hvB : forall j k : Nat, allB M (vecN q (g0 :: g) (den E r) (den x r) (den y r) k j) := fun j k =>
    allB_mono (q + 1) M hP1M _ (allB_vecN q _ _ _ _ j k)
  have step : forall j : Nat, Nat.lt j (den n r) ->
      VB W (G := .list .nat :: .nat :: G) (appT (.var .z) (.cons (coefT (w2 x) (w2 y) (w2 ng) (w2 p) (w2 d) (w2 E) (addT (w2 i) (.var (.s .z)))) .nil))
        (Env.cons (t := .list .nat) (vecN q (g0 :: g) (den E r) (den x r) (den y r) (den i r) j) (Env.cons (t := .nat) j r)) := by
    intro j hj
    have hjn : Nat.le j (den n r) := Nat.le_of_lt hj
    have hjN : j + 1 <= N := Nat.le_trans hj hnN
    have hjM : j <= M := Nat.le_trans hjn (Nat.le_trans (Nat.le_add_left _ _) hin)
    generalize hacc : vecN q (g0 :: g) (den E r) (den x r) (den y r) (den i r) j = acc
    have hAB : allB M acc := hacc ▸ hvB j (den i r)
    have hAN : acc.length = j := hacc ▸ len_vecN q _ _ _ _ j (den i r)
    have hng' : den (w2 ng) (Env.cons (t := .list .nat) acc (Env.cons (t := .nat) j r)) = mapMd (q + 1) (mulL q (g0 :: g)) := (den_w2 ng r j acc).trans hng
    have hp' : den (w2 p) (Env.cons (t := .list .nat) acc (Env.cons (t := .nat) j r)) = q + 1 := (den_w2 p r j acc).trans hp
    have hd' : den (w2 d) (Env.cons (t := .list .nat) acc (Env.cons (t := .nat) j r)) = g.length + 1 := (den_w2 d r j acc).trans hd
    have vI : VB W (addT (w2 i) (.var (.s .z))) (Env.cons (t := .list .nat) acc (Env.cons (t := .nat) j r)) :=
      vb_add M W hM (w2 i) (.var (.s .z)) (Env.cons (t := .list .nat) acc (Env.cons (t := .nat) j r)) (vb_w2 W i r j acc vi) (by exact nb M W hM j hjM)
        (Eq.mpr (congrArg (fun z => Nat.le (Nat.add z j) M) (den_w2 i r j acc))
          (Nat.le_trans (Nat.add_le_add_left hjn _) hin))
    have vC := vb_coefT q g0 M N W g h8 h3 hW hP hPP hS hSP hcI hE hNM hAA hq2 hq1 hDM hN2
      (w2 x) (w2 y) (w2 ng) (w2 p) (w2 d) (w2 E) (addT (w2 i) (.var (.s .z))) (Env.cons (t := .list .nat) acc (Env.cons (t := .nat) j r))
      (vb_w2 W x r j acc vx) (vb_w2 W y r j acc vy) (vb_w2 W ng r j acc vng) (vb_w2 W p r j acc vp) (vb_w2 W d r j acc vd)
      (vb_w2 W E r j acc vE) vI hng' hp' hd'
      (Eq.mpr (congrArg (allB q) (den_w2 x r j acc)) hxB)
      (Eq.mpr (congrArg (fun l : List Nat => l.length <= g.length + 1) (den_w2 x r j acc)) hxN)
      (Eq.mpr (congrArg (allB q) (den_w2 y r j acc)) hyB)
      (Eq.mpr (congrArg (fun l : List Nat => l.length <= g.length + 1) (den_w2 y r j acc)) hyN)
    have eC := den_coefT q g0 g (w2 x) (w2 y) (w2 ng) (w2 p) (w2 d) (w2 E) (addT (w2 i) (.var (.s .z))) (Env.cons (t := .list .nat) acc (Env.cons (t := .nat) j r)) hp' hng' hd'
    have hcM : Nat.le (den (coefT (w2 x) (w2 y) (w2 ng) (w2 p) (w2 d) (w2 E) (addT (w2 i) (.var (.s .z)))) (Env.cons (t := .list .nat) acc (Env.cons (t := .nat) j r))) M :=
      Eq.mpr (congrArg (fun z => Nat.le z M) eC) (Nat.le_trans (idx_le q _ _ (q + 1)) hP1M)
    have vCons : VB W (Tm.cons (coefT (w2 x) (w2 y) (w2 ng) (w2 p) (w2 d) (w2 E) (addT (w2 i) (.var (.s .z)))) .nil) (Env.cons (t := .list .nat) acc (Env.cons (t := .nat) j r)) :=
      ⟨by exact hcl [_] ⟨hcM, True.intro⟩ h1N, vC, by exact hcl [] True.intro (Nat.zero_le N)⟩
    have vA : VB W (G := .list .nat :: .nat :: G) (.var .z) (Env.cons (t := .list .nat) acc (Env.cons (t := .nat) j r)) :=
      by exact hcl acc hAB (Nat.le_trans (Nat.le_of_eq hAN) (Nat.le_trans (Nat.le_succ j) hjN))
    exact vb_app W (.var .z) (Tm.cons (coefT (w2 x) (w2 y) (w2 ng) (w2 p) (w2 d) (w2 E) (addT (w2 i) (.var (.s .z)))) .nil) (Env.cons (t := .list .nat) acc (Env.cons (t := .nat) j r)) vA vCons
      (hcl (List.append acc [den (coefT (w2 x) (w2 y) (w2 ng) (w2 p) (w2 d) (w2 E) (addT (w2 i) (.var (.s .z)))) (Env.cons (t := .list .nat) acc (Env.cons (t := .nat) j r))]) (allB_app M acc _ hAB ⟨hcM, True.intro⟩)
        (Nat.le_trans (Nat.le_of_eq ((len_app1 _ acc).trans (congrArg Nat.succ hAN))) hjN))
  refine ⟨?_, vn, by exact hcl [] True.intro (Nat.zero_le N), fun j hj => ?_⟩
  · refine Eq.mpr (congrArg (fun s : List Nat => (cV (vc (.list .nat) s)).length <= W)
      (vec_run q g0 g x y ng p d E i r hp hng hd (den n r))) ?_
    exact hcl _ (hvB _ _) (Nat.le_trans (Nat.le_of_eq (len_vecN q _ _ _ _ _ _)) hnN)
  · refine Eq.mpr (congrArg (fun s : List Nat => VB W (G := .list .nat :: .nat :: G) (appT (.var .z) (.cons (coefT (w2 x) (w2 y) (w2 ng) (w2 p) (w2 d) (w2 E) (addT (w2 i) (.var (.s .z)))) .nil))
      (Env.cons (t := .list .nat) s (Env.cons (t := .nat) j r))) (vec_run q g0 g x y ng p d E i r hp hng hd j)) ?_
    exact step j hj

end

end Found.Pnp3199

#print axioms Found.Pnp3199.allB_vecN
#print axioms Found.Pnp3199.len_vecN
#print axioms Found.Pnp3199.vb_w2
#print axioms Found.Pnp3199.vb_vecT
