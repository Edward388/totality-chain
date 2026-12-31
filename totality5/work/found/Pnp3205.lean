/-
  T330 piece 3205. found/Pnp3205 -- chain 3, step C3-7 s4 (TLA9f-18m, route R2): the value bound of seedT. seedT maps,
  over all tuples of pairs of field elements, the map of vecT over the tuple. The pair list and the tuple list are
  bounded by vb_prodGT and vb_tupGT (Pnp3155) with the code bounds of Pnp3204; every vecT instance by vb_vecT (Pnp3199);
  every vector of the result has entries at most q + 1 and length n, so a row codes at most cIn and the whole seed list
  at most cOut (row_code, vb_seedT).
    * PRt, LPRt, vb_w3, cIn, cOut, row_code, vb_seedT.
  CIC dependence: none.
-/
import found.Pnp3204
namespace Found.Pnp3205
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren wk1 agree_wk1)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3011 (vb_ren)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3145 (vecT den_vecT)
open Found.Pnp3150 (mapGT tupGT prodGT den_mapGT den_tupGT den_prodGT)
open Found.Pnp3152 (w3 den_w3 seedT)
open Found.Pnp3154 (vb_mapGT)
open Found.Pnp3155 (vb_prodGT vb_tupGT)
open Found.Pnp3159 (le3)
open Found.Pnp3171 (cS)
open Found.Pnp3179 (cPP)
open Found.Pnp3188 (cSP)
open Found.Pnp3196 (cE)
open Found.Pnp3197 (cI)
open Found.Pnp3199 (allB_vecN len_vecN vb_vecT)
open Found.Pnp3202 (pow_mono)
open Found.Pnp3204 (mem_mapI mem_prodI mem_tupI len_mapL2 len_prodL len_tupL cPr cTu cTL code_pr code_list code_tu
  code_tupL Bd InAll)
open LibAccFqRounds (mapL tupL prodL)

abbrev PRt : Ty := .prod (.list .nat) (.list .nat)
abbrev LPRt : Ty := .list PRt

/-- code bounds of a row (one tuple's vectors) and of the seed list. -/
def cIn (M B T : Nat) : Nat := T * (2 * cL M B + 2) + 2
def cOut (M B T K : Nat) : Nat := K * (2 * cIn M B T + 2) + 2

section
variable {G : List Ty}

theorem vb_w3 (W : Nat) {t : Ty} (x : Tm G t) (r : Env G) (u : Ty.D LPRt) (pr : Ty.D PRt) (h : VB W x r) :
    VB W (w3 x) (Env.cons (t := PRt) pr (Env.cons (t := LPRt) u r)) :=
  vb_ren W (ren x (wk1 LPRt)) (wk1 PRt) (Env.cons (t := LPRt) u r) _ (agree_wk1 PRt _ pr)
    (vb_ren W x (wk1 LPRt) r _ (agree_wk1 LPRt r u) h)

theorem nil_code (W : Nat) (t : Ty) (h8 : 8 <= W) : (cV (vc (.list t) ([] : List (Ty.D t)))).length <= W :=
  Nat.le_trans (code_list t 0 0 [] (fun _ h => nomatch h) (Nat.le_refl 0)) (Nat.le_trans (Nat.le_add_left 2 6) h8)

/-- **every row of the seed list codes at most cIn.** -/
theorem row_code (q g0 M B T : Nat) (g : List Nat) (hP1M : q + 1 <= M)
    (ng : Tm G (.list .nat)) (p d E n : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1)
    (hnB : Nat.le (den n r) B) (τ : List (List Nat × List Nat)) (hT : τ.length <= T) :
    (cV (vc (.list (.list .nat)) (mapL (fun pr : Ty.D PRt => den (G := PRt :: LPRt :: G) (vecT (.fst (.var .z)) (.snd (.var .z)) (w3 ng) (w3 p) (w3 d) (w3 E) .zero (w3 n)) (Env.cons (t := PRt) pr (Env.cons (t := LPRt) τ r))) τ))).length
      <= cIn M B T :=
  code_list (.list .nat) (cL M B) T _ (fun a ha => (mem_mapI _ τ ha).elim (fun pr hpr => by
      have e := den_vecT q g0 g (G := PRt :: LPRt :: G) (.fst (.var .z)) (.snd (.var .z)) (w3 ng) (w3 p) (w3 d) (w3 E) .zero (w3 n)
        (Env.cons (t := PRt) pr (Env.cons (t := LPRt) τ r)) ((den_w3 p r τ pr).trans hp) ((den_w3 ng r τ pr).trans hng) ((den_w3 d r τ pr).trans hd)
      refine Eq.mpr (congrArg (fun v : List Nat => (cV (vc (.list .nat) v)).length <= cL M B) (hpr.2.trans e)) ?_
      refine codeL M B _ (allB_mono (q + 1) M hP1M _ (allB_vecN q _ _ _ _ _ _)) ?_
      exact Nat.le_trans (Nat.le_of_eq (len_vecN q _ _ _ _ _ _))
        (Eq.mpr (congrArg (fun k => Nat.le k B) (den_w3 n r τ pr)) hnB)))
    (Nat.le_trans (Nat.le_of_eq (len_mapL2 _ τ)) hT)

/-- **the value bound of seedT.** -/
theorem vb_seedT (q g0 M N B T K W : Nat) (g : List Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hSP : cSP M N <= W) (hcI : cI M N <= W) (hE : cE M N <= W) (hNM : N <= M)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hN2 : g.length + 1 + (g.length + 1) + 1 <= N) (hDB : g.length + 1 <= B)
    (hL : cL M B <= W) (hPr : cPr M B <= W) (hTu : cTu M B T <= W) (hTL : cTL M B T K <= W)
    (hPL : K * (2 * cPr M B + 2) + 2 <= W) (hIn : cIn M B T <= W) (hOut : cOut M B T K <= W)
    (ng : Tm G (.list .nat)) (els' : Tm G (.list (.list .nat))) (p d E n t : Tm G .nat) (r : Env G)
    (vng : VB W ng r) (vels : VB W els' r) (vp : VB W p r) (vd : VB W d r) (vE : VB W E r) (vn : VB W n r)
    (vt : VB W t r)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1)
    (hX : Bd q (g.length + 1) (den els' r)) (hX1 : 1 <= (den els' r).length)
    (hXX : Nat.le ((den els' r).length * (den els' r).length) K)
    (hK : Nat.le (Nat.pow ((den els' r).length * (den els' r).length) (den t r)) K)
    (htT : Nat.le (den t r) T) (hnM : Nat.le (den n r) M) (hnN : Nat.le (den n r) N) (hnB : Nat.le (den n r) B) :
    VB W (seedT ng els' p d E n t) r := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hP1M : q + 1 <= M := Nat.le_of_lt hq1
  have hqM : q <= M := Nat.le_trans (Nat.le_succ q) hP1M
  generalize hXv : den els' r = X at hX hX1 hXX hK
  have hXB : Bd M B X := fun x hx => ⟨allB_mono q M hqM x (hX x hx).1, Nat.le_trans (hX x hx).2 hDB⟩
  have hPX : den (prodGT els' els') r = prodL X X := (den_prodGT els' els' r).trans (by rw [hXv])
  have hTX : den (tupGT (prodGT els' els') t) r = tupL (prodL X X) (den t r) :=
    (den_tupGT (prodGT els' els') t r).trans (congrArg (fun l => tupL l (den t r)) hPX)
  have h11 : 1 <= X.length * X.length := Nat.mul_le_mul hX1 hX1
  have vPr : VB W (prodGT els' els') r := by
    refine vb_prodGT W els' els' r vels vels ?_
    rw [hXv]
    exact Nat.le_trans (code_list PRt (cPr M B) K _ (fun z hz => by
        have hm := mem_prodI X X z hz
        exact code_pr M B z.1 z.2 (hXB _ hm.1).1 (hXB _ hm.1).2 (hXB _ hm.2).1 (hXB _ hm.2).2)
      (Nat.le_trans (Nat.le_of_eq (len_prodL X X)) hXX)) hPL
  have vTup : VB W (tupGT (prodGT els' els') t) r :=
    vb_tupGT W (prodGT els' els') t r vPr vt (fun j hj =>
      Eq.mpr (congrArg (fun l => (cV (vc (.list LPRt) (tupL l j))).length <= W) hPX)
        (Nat.le_trans (code_tupL M B T K X hXB j (Nat.le_trans hj htT)
          (Nat.le_trans (pow_mono _ j h11 _ hj) hK)) hTL))
  have hf : forall τ : Ty.D LPRt, List.Mem τ (den (tupGT (prodGT els' els') t) r) ->
      VB W (G := LPRt :: G) (mapGT (vecT (.fst (.var .z)) (.snd (.var .z)) (w3 ng) (w3 p) (w3 d) (w3 E) .zero (w3 n)) (.var .z)) (Env.cons (t := LPRt) τ r) := by
    intro τ hτ
    have hm := mem_tupI (prodL X X) (den t r) τ (Eq.mp (congrArg (List.Mem τ) hTX) hτ)
    have hτT : τ.length <= T := Nat.le_trans (Nat.le_of_eq hm.1) htT
    refine vb_mapGT W (vecT (.fst (.var .z)) (.snd (.var .z)) (w3 ng) (w3 p) (w3 d) (w3 E) .zero (w3 n)) (Env.cons (t := LPRt) τ r) (.var .z)
      (by exact Nat.le_trans (code_tu M B T X hXB τ hm.2 hτT) hTu) (nil_code W _ h8) (fun pr hpr => ?_)
      (by exact Nat.le_trans (row_code q g0 M B T g hP1M ng p d E n r hp hng hd hnB τ hτT) hIn)
    have hmp := mem_prodI X X pr (hm.2 pr hpr)
    have hx := hX _ hmp.1
    have hy := hX _ hmp.2
    have hprc : (cV (vc PRt pr)).length <= W :=
      Nat.le_trans (code_pr M B pr.1 pr.2 (hXB _ hmp.1).1 (hXB _ hmp.1).2 (hXB _ hmp.2).1 (hXB _ hmp.2).2) hPr
    have vx : VB W (G := PRt :: LPRt :: G) (.fst (.var .z)) (Env.cons (t := PRt) pr (Env.cons (t := LPRt) τ r)) :=
      ⟨by exact Nat.le_trans (codeL M B pr.1 (hXB _ hmp.1).1 (hXB _ hmp.1).2) hL, by exact hprc⟩
    have vy : VB W (G := PRt :: LPRt :: G) (.snd (.var .z)) (Env.cons (t := PRt) pr (Env.cons (t := LPRt) τ r)) :=
      ⟨by exact Nat.le_trans (codeL M B pr.2 (hXB _ hmp.2).1 (hXB _ hmp.2).2) hL, by exact hprc⟩
    have vi : VB W (G := PRt :: LPRt :: G) .zero (Env.cons (t := PRt) pr (Env.cons (t := LPRt) τ r)) := by exact nb M W hM 0 (Nat.zero_le M)
    have hin : Nat.le (Nat.add (den (G := PRt :: LPRt :: G) .zero (Env.cons (t := PRt) pr (Env.cons (t := LPRt) τ r))) (den (w3 n) (Env.cons (t := PRt) pr (Env.cons (t := LPRt) τ r)))) M := by
      show Nat.le (Nat.add 0 (den (w3 n) (Env.cons (t := PRt) pr (Env.cons (t := LPRt) τ r)))) M
      rw [den_w3 n r τ pr]
      exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) hnM
    exact vb_vecT q g0 M N W g h8 h3 hW hP hPP hS hSP hcI hE hNM hAA hq2 hq1 hDM hN2
      (.fst (.var .z)) (.snd (.var .z)) (w3 ng) (w3 p) (w3 d) (w3 E) .zero (w3 n) (Env.cons (t := PRt) pr (Env.cons (t := LPRt) τ r))
      vx vy (vb_w3 W ng r τ pr vng) (vb_w3 W p r τ pr vp) (vb_w3 W d r τ pr vd) (vb_w3 W E r τ pr vE) vi
      (vb_w3 W n r τ pr vn) ((den_w3 ng r τ pr).trans hng) ((den_w3 p r τ pr).trans hp) ((den_w3 d r τ pr).trans hd)
      (by exact hx.1) (by exact hx.2) (by exact hy.1) (by exact hy.2) hin
      (Eq.mpr (congrArg (fun k => Nat.le k N) (den_w3 n r τ pr)) hnN)
  have hlen : (den (tupGT (prodGT els' els') t) r).length = Nat.pow (X.length * X.length) (den t r) :=
    (congrArg List.length hTX).trans ((len_tupL _ _).trans (congrArg (fun k => Nat.pow k (den t r)) (len_prodL X X)))
  refine vb_mapGT W (mapGT (vecT (.fst (.var .z)) (.snd (.var .z)) (w3 ng) (w3 p) (w3 d) (w3 E) .zero (w3 n)) (.var .z)) r (tupGT (prodGT els' els') t) vTup (nil_code W _ h8) hf ?_
  refine Nat.le_trans (code_list (.list (.list .nat)) (cIn M B T) K _ (fun a ha => ?_)
    (Nat.le_trans (Nat.le_of_eq ((len_mapL2 _ _).trans hlen)) hK)) hOut
  refine (mem_mapI _ _ ha).elim (fun τ hτ => ?_)
  have hm := mem_tupI (prodL X X) (den t r) τ (Eq.mp (congrArg (List.Mem τ) hTX) hτ.1)
  refine Eq.mpr (congrArg (fun v : List (List Nat) => (cV (vc (.list (.list .nat)) v)).length <= cIn M B T)
    (hτ.2.trans (den_mapGT (vecT (.fst (.var .z)) (.snd (.var .z)) (w3 ng) (w3 p) (w3 d) (w3 E) .zero (w3 n)) (.var .z) (Env.cons (t := LPRt) τ r)))) ?_
  exact row_code q g0 M B T g hP1M ng p d E n r hp hng hd hnB τ (Nat.le_trans (Nat.le_of_eq hm.1) htT)

end

end Found.Pnp3205

#print axioms Found.Pnp3205.vb_w3
#print axioms Found.Pnp3205.nil_code
#print axioms Found.Pnp3205.row_code
#print axioms Found.Pnp3205.vb_seedT
