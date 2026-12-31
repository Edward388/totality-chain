/-
  T330 piece 3198. found/Pnp3198 -- chain 3, step C3-7 s4 (TLA9f-18f, route R2): the value bound of coefT. The coefficient
  coefT x y ng p d E i = idxT (trcT (qmulT y (powT (qoneT ng p d) x ng p d i) ng p d) ng p d E) ng p d p is a chain of
  the bounded pieces: the one (vb_qoneT), the power x^i (vb_powT), the product with y (vb_qmulT), the trace (vb_trcT) and
  the index search up to p = q + 1 (vb_idxT). Every intermediate value has entries at most q and length at most |g| + 1,
  so coefT satisfies the value bound when x and y have entries at most q and length at most |g| + 1 (vb_coefT).
    * vb_coefT.
  CIC dependence: none.
-/
import found.Pnp3197
import found.Pnp3145
namespace Found.Pnp3198
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB cL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3136 (qmulT den_qmulT)
open Found.Pnp3138 (powT den_powT)
open Found.Pnp3141 (qoneT den_qoneT trcT den_trcT)
open Found.Pnp3145 (coefT)
open Found.Pnp3159 (le3)
open Found.Pnp3171 (cS)
open Found.Pnp3179 (cPP)
open Found.Pnp3183 (vb_qmulT)
open Found.Pnp3188 (allB_qmulN len_qmulN allB_powN len_powN cSP)
open Found.Pnp3190 (vb_powT)
open Found.Pnp3193 (vb_qoneT)
open Found.Pnp3194 (h1g allB_qoneN len_qoneN)
open Found.Pnp3195 (vb_trcT allB_trcN len_trcN)
open Found.Pnp3196 (cE)
open Found.Pnp3197 (cI vb_idxT)

section
variable {G : List Ty}

/-- **the value bound of coefT.** -/
theorem vb_coefT (q g0 M N W : Nat) (g : List Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hSP : cSP M N <= W) (hcI : cI M N <= W) (hE : cE M N <= W) (hNM : N <= M)
    (hAA : q + q * q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (hDM : g.length + 1 <= M) (hN2 : g.length + 1 + (g.length + 1) + 1 <= N)
    (x y ng : Tm G (.list .nat)) (p d E i : Tm G .nat) (r : Env G)
    (vx : VB W x r) (vy : VB W y r) (vng : VB W ng r) (vp : VB W p r) (vd : VB W d r) (vE : VB W E r) (vi : VB W i r)
    (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hp : den p r = q + 1) (hd : den d r = g.length + 1)
    (hxB : allB q (den x r)) (hxN : (den x r).length <= g.length + 1)
    (hyB : allB q (den y r)) (hyN : (den y r).length <= g.length + 1) :
    VB W (coefT x y ng p d E i) r := by
  have hqM : q <= M := Nat.le_trans (Nat.le_add_right q q) hq2
  have hP1M : q + 1 <= M := Nat.le_of_lt hq1
  have hDN : g.length + 1 + 1 <= N :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right (g.length + 1) (g.length + 1)) 1) hN2
  have hG1N : g.length + 1 <= N := Nat.le_trans (Nat.le_succ _) hDN
  have hNGB : allB q (den ng r) := Eq.mpr (congrArg (allB q) hng) (Found.Pnp3169.allB_mapMd q _)
  have hNGN : (den ng r).length <= N := Eq.mpr (congrArg (fun l : List Nat => l.length <= N) hng)
    (Nat.le_trans (Nat.le_of_eq (Found.Pnp3189.len_NG q g0 g)) hG1N)
  have vO := vb_qoneT q M N W (g.length + 1) h8 h3 hW hP hS hAA hq2 hq1 (h1g g) hDN ng p d r vng vp vd hp hd hNGB hNGN
  have eO := den_qoneT q g0 g ng p d r hp hng hd
  have hoB : allB q (den (qoneT ng p d) r) := Eq.mpr (congrArg (allB q) eO) (allB_qoneN q g0 g)
  have hoN : (den (qoneT ng p d) r).length <= g.length + 1 :=
    Eq.mpr (congrArg (fun l : List Nat => l.length <= g.length + 1) eO) (len_qoneN q g0 g)
  have vPw := vb_powT q g0 M N W (g.length + 1) g h8 h3 hW hP hPP hS hSP hAA hq2 hq1 hDM hDN
    (qoneT ng p d) x ng p d i r vO vx vng vp vd vi hng hp hd hoB hoN hxB (Nat.le_refl _)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hxN (g.length + 1)) 1) hN2)
  have ePw := den_powT q g0 g (qoneT ng p d) x ng p d i r hp hng hd
  have hwB : allB q (den (powT (qoneT ng p d) x ng p d i) r) :=
    Eq.mpr (congrArg (allB q) ePw) (allB_powN q g0 g _ _ hoB _)
  have hwN : (den (powT (qoneT ng p d) x ng p d i) r).length <= g.length + 1 :=
    Eq.mpr (congrArg (fun l : List Nat => l.length <= g.length + 1) ePw) (len_powN q g0 g _ _ (g.length + 1) hoN (Nat.le_refl _) _)
  have vQ := vb_qmulT q M N W (g.length + 1) h8 h3 hW hP hPP hS hAA hq2 hq1 (h1g g) hDN
    y (powT (qoneT ng p d) x ng p d i) ng p d r vy vPw vng vp vd hp hd hyB hwB hNGB
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hyN hwN) 1) hN2) hNGN
  have eQ := den_qmulT q g0 g y (powT (qoneT ng p d) x ng p d i) ng p d r hp hng hd
  have vTr := vb_trcT q g0 M N W g h8 h3 hW hP hPP hS hSP hAA hq2 hq1 hDM hN2
    (qmulT y (powT (qoneT ng p d) x ng p d i) ng p d) ng p d E r vQ vng vp vd vE hng hp hd
    (Eq.mpr (congrArg (allB q) eQ) (allB_qmulN q g0 g _ _))
    (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eQ) (Nat.le_trans (len_qmulN q g0 g _ _) hG1N))
  have eT := den_trcT q g0 g (qmulT y (powT (qoneT ng p d) x ng p d i) ng p d) ng p d E r hp hng hd
  exact vb_idxT q g0 M N W g h8 h3 hW hP hPP hS hcI hE hNM hAA hq2 hq1 hDM hDN
    (trcT (qmulT y (powT (qoneT ng p d) x ng p d i) ng p d) ng p d E) ng p d p r vTr vng vp vd vp hng hp hd
    (Eq.mpr (congrArg (allB M) eT) (allB_mono q M hqM _ (allB_trcN q g0 g _ _)))
    (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eT) (Nat.le_trans (len_trcN q g0 g _ _) hG1N))
    (Eq.mpr (congrArg (fun z => Nat.le z M) hp) hP1M)

end

end Found.Pnp3198

#print axioms Found.Pnp3198.vb_coefT
