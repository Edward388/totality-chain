/-
  T330 piece 3188. found/Pnp3188 -- chain 3, step C3-7 s4 (TLA9f-17b, route R2): value facts for the seed-field power.
  The product qmulN q (g0 :: g) a b is the trimmed remainder of the trimmed product (qmul_rem, from rem_divN), so its
  entries are at most q (allB_qmulN) and its length at most |g| + 1 (len_qmulN). Hence every power powN keeps the
  entries at most q when o does (allB_powN) and its length at most D0 when |o| <= D0 and |g| + 1 <= D0 (len_powN).
  The state (acc, (a, (ng, (p, d)))) of powT codes in at most cSP M N bits when its lists have entries at most M and
  length at most N and p, d <= M (codeSP).
    * qmul_rem, allB_qmulN, len_qmulN, allB_powN, len_powN, cNN, codeNN, c3, code3, c4, code4, cSP, codeSP.
  CIC dependence: none.
-/
import found.Pnp3186
namespace Found.Pnp3188
set_option autoImplicit false
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2999 (cvN_le)
open Found.Pnp3005 (allB cL codeL)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3120 (remF rem_divN)
open Found.Pnp3132 (mulLN trimN qmulN)
open Found.Pnp3138 (powN SP)
open Found.Pnp3169 (allB_remF len_remF)
open Found.Pnp3177 (allB_trimN len_trimN)

theorem qmul_rem (q g0 : Nat) (g a b : List Nat) :
    qmulN q (g0 :: g) a b = trimN (remF q (mapMd (q + 1) (mulL q (g0 :: g))) (g.length + 1) (trimN (mulLN q a b))) :=
  congrArg trimN (rem_divN q g0 g (trimN (mulLN q a b)))

theorem allB_qmulN (q g0 : Nat) (g a b : List Nat) : allB q (qmulN q (g0 :: g) a b) := by
  rw [qmul_rem]
  exact allB_trimN q _ (allB_remF q _ _ _)

theorem len_qmulN (q g0 : Nat) (g a b : List Nat) : (qmulN q (g0 :: g) a b).length <= g.length + 1 := by
  rw [qmul_rem]
  exact Nat.le_trans (len_trimN _) (len_remF q _ _ (Nat.succ_le_succ (Nat.zero_le _)) _)

theorem allB_powN (q g0 : Nat) (g A o : List Nat) (ho : allB q o) : forall e : Nat, allB q (powN q (g0 :: g) A o e)
  | 0 => ho
  | e + 1 => allB_qmulN q g0 g (powN q (g0 :: g) A o e) A

theorem len_powN (q g0 : Nat) (g A o : List Nat) (D0 : Nat) (ho : o.length <= D0) (hg : g.length + 1 <= D0) :
    forall e : Nat, (powN q (g0 :: g) A o e).length <= D0
  | 0 => ho
  | e + 1 => Nat.le_trans (len_qmulN q g0 g (powN q (g0 :: g) A o e) A) hg

def cNN (M : Nat) : Nat := (6 * M + 2) + (6 * M + 2) + 2 + (6 * M + 2)

theorem codeNN (M p d : Nat) (hp : p <= M) (hd : d <= M) :
    (cV (vc (.prod .nat .nat) ((p, d) : Ty.D (.prod .nat .nat)))).length <= cNN M := by
  show (Found.Pnp4.enc (cV (vcN p)) (cV (vcN d))).length <= _
  rw [enc_len]
  have h1 := cvN_le p M hp
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h1) (Nat.le_refl 2)) (cvN_le d M hd)

def c3 (M N : Nat) : Nat := cL M N + cL M N + 2 + cNN M

theorem code3 (M N : Nat) (ng : List Nat) (p d : Nat) (hg : allB M ng) (hgn : ng.length <= N) (hp : p <= M) (hd : d <= M) :
    (cV (vc (.prod (.list .nat) (.prod .nat .nat)) ((ng, (p, d)) : Ty.D (.prod (.list .nat) (.prod .nat .nat))))).length <= c3 M N := by
  show (Found.Pnp4.enc (cV (vcL (vc .nat) ng)) (cV (vc (.prod .nat .nat) ((p, d) : Ty.D (.prod .nat .nat))))).length <= _
  rw [enc_len]
  have h1 := codeL M N ng hg hgn
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h1) (Nat.le_refl 2)) (codeNN M p d hp hd)

def c4 (M N : Nat) : Nat := cL M N + cL M N + 2 + c3 M N

theorem code4 (M N : Nat) (a ng : List Nat) (p d : Nat) (ha : allB M a) (han : a.length <= N)
    (hg : allB M ng) (hgn : ng.length <= N) (hp : p <= M) (hd : d <= M) :
    (cV (vc (.prod (.list .nat) (.prod (.list .nat) (.prod .nat .nat)))
      ((a, (ng, (p, d))) : Ty.D (.prod (.list .nat) (.prod (.list .nat) (.prod .nat .nat)))))).length <= c4 M N := by
  show (Found.Pnp4.enc (cV (vcL (vc .nat) a))
    (cV (vc (.prod (.list .nat) (.prod .nat .nat)) ((ng, (p, d)) : Ty.D (.prod (.list .nat) (.prod .nat .nat)))))).length <= _
  rw [enc_len]
  have h1 := codeL M N a ha han
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h1) (Nat.le_refl 2)) (code3 M N ng p d hg hgn hp hd)

def cSP (M N : Nat) : Nat := cL M N + cL M N + 2 + c4 M N

theorem codeSP (M N : Nat) (acc a ng : List Nat) (p d : Nat) (hc : allB M acc) (hcn : acc.length <= N)
    (ha : allB M a) (han : a.length <= N) (hg : allB M ng) (hgn : ng.length <= N) (hp : p <= M) (hd : d <= M) :
    (cV (vc SP ((acc, (a, (ng, (p, d)))) : Ty.D SP))).length <= cSP M N := by
  show (Found.Pnp4.enc (cV (vcL (vc .nat) acc))
    (cV (vc (.prod (.list .nat) (.prod (.list .nat) (.prod .nat .nat)))
      ((a, (ng, (p, d))) : Ty.D (.prod (.list .nat) (.prod (.list .nat) (.prod .nat .nat))))))).length <= _
  rw [enc_len]
  have h1 := codeL M N acc hc hcn
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h1) (Nat.le_refl 2)) (code4 M N a ng p d ha han hg hgn hp hd)

end Found.Pnp3188

#print axioms Found.Pnp3188.qmul_rem
#print axioms Found.Pnp3188.allB_qmulN
#print axioms Found.Pnp3188.len_qmulN
#print axioms Found.Pnp3188.allB_powN
#print axioms Found.Pnp3188.len_powN
#print axioms Found.Pnp3188.codeNN
#print axioms Found.Pnp3188.code3
#print axioms Found.Pnp3188.code4
#print axioms Found.Pnp3188.codeSP
