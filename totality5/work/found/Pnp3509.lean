/-
  T330 piece 3509. found/Pnp3509 -- chain 3, step c5d-13e: value bound for the layer bound list bdOfT.
  bdOfT Gt E folds over the layer list, putting (Eb k t E, BP n k t E) in front for each layer (k, n, t). Every value
  of the fold is a suffix of the result (lrec_all, Pnp3479), each layer is an entry of Gt, so its fields code no longer
  than Gt, and the two new numbers are bounded by vb_EbT and vb_BPT (Pnp3507). So bdOfT stays below W when Gt and E do,
  the result codes at most W, and every layer meets the numeric hypotheses of vb_BPT with both numbers at most M
  (vb_bdOfT).
    * stepBd, vb_bdOfT (with Pnp3404.cl, cr).
  CIC dependence: none.
-/
import found.Pnp3507
import found.Pnp3479
import found.Pnp3155
namespace Found.Pnp3509
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3304 (wk3 agree_wk3)
open Found.Pnp3306 (glTy)
open Found.Pnp3307 (EbT den_EbT BPT den_BPT bdOfT)
open Found.Pnp3479 (Suf lrec_all mem_suf)

variable {G : List Ty}

/-- the step term of bdOfT. -/
def stepBd (E : Tm G .nat) : Tm (.list (.prod .nat .nat) :: glTy :: .list glTy :: G) (.list (.prod .nat .nat)) :=
  .cons (.pair (EbT (.fst (.snd (.var (.s .z)))) (.snd (.snd (.snd (.var (.s .z))))) (ren E wk3))
    (BPT (.fst (.snd (.snd (.var (.s .z))))) (.fst (.snd (.var (.s .z)))) (.snd (.snd (.snd (.var (.s .z))))) (ren E wk3)))
    (.var .z)

/-- **the layer bound list.** -/
theorem vb_bdOfT (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 6 * 8 + 2 <= V) (h8M : 8 <= M)
    (Gt : Tm G (.list glTy)) (E : Tm G .nat) (r : Env G) (hG : VB V Gt r) (hE : VB V E r) (hEM : Nat.le (den E r) M)
    (hout : (cV (vc (.list (.prod .nat .nat)) (den (bdOfT Gt E) r))).length <= V)
    (hx : forall (x : Ty.D glTy) (tl : List (Ty.D glTy)), Suf (x :: tl) (den Gt r) ->
      Nat.le (Nat.mul 8 x.2.2.1) M /\ Nat.le (Nat.mul (Nat.mul 8 x.2.2.1) (Nat.succ x.2.1)) M /\
      Nat.le x.2.2.2 M /\ Nat.le (Nat.mul x.2.2.2 x.2.1) M /\ Nat.le (Nat.succ x.2.1) M /\
      (forall i, Nat.le i (den E r) -> Nat.le (LibAccLucasB.pp (Nat.succ x.2.1) i) M) /\
      (forall i, Nat.le i (den E r) -> Nat.le (LibAccGateDeg.dE x.2.1 i) M) /\
      (forall j, Nat.le j (LibAccLayerDeg.Eb x.2.1 x.2.2.2 (den E r)) ->
        Nat.le (Nat.pow (Nat.mul (Nat.mul 8 x.2.2.1) (Nat.succ x.2.1)) j) M) /\
      Nat.le (LibAccLayerDeg.Eb x.2.1 x.2.2.2 (den E r)) M /\
      Nat.le (LibAccLayerNormP.BP x.2.2.1 x.2.1 x.2.2.2 (den E r)) M) :
    VB V (bdOfT Gt E) r := by
  have hM : 6 * M + 2 <= V := Found.Pnp3159.le3 (6 * M + 2) V h3
  have hV8 : 8 <= V := Nat.le_trans (Nat.le_add_right 8 42) h8
  have cG : (cV (vc (.list glTy) (den Gt r))).length <= V := vb_res V Gt r hG
  refine ⟨hout, hG, Nat.le_trans (Found.Pnp3155.code_nil_le _ _) hout, ?_⟩
  refine lrec_all _ _ (fun acc => (cV (vc (.list (.prod .nat .nat)) acc)).length) V
    (fun x tl acc => VB V (stepBd E) (Env.cons (t := .list (.prod .nat .nat)) acc (Env.cons (t := glTy) x (Env.cons (t := .list glTy) tl r))))
    (fun x tl acc => Found.Pnp3154.code_tail (.prod .nat .nat) _ acc) (den Gt r) ?_ hout
  intro x tl acc hs hc
  obtain ⟨h8n, hb, htM, htk, hkM, hpp, hd, hpw, hEb, hBP⟩ := hx x tl hs
  let env : Env (.list (.prod .nat .nat) :: glTy :: .list glTy :: G) :=
    Env.cons (t := .list (.prod .nat .nat)) acc (Env.cons (t := glTy) x (Env.cons (t := .list glTy) tl r))
  have eE : den (ren E wk3) env = den E r := den_ren E wk3 r env (agree_wk3 (a := .list (.prod .nat .nat)) (b := glTy) (c := .list glTy) r acc x tl)
  have cx : (cV (vc glTy x)).length <= V := match hs with
    | ⟨v, e⟩ => Nat.le_trans (Found.Pnp3155.code_mem glTy (e ▸ mem_suf x tl v)) cG
  have c2 : (cV (vc (.prod .nat (.prod .nat .nat)) x.2)).length <= V := Nat.le_trans (Found.Pnp3404.cr x) cx
  have c22 : (cV (vc (.prod .nat .nat) x.2.2)).length <= V := Nat.le_trans (Found.Pnp3404.cr x.2) c2
  have vX : VB V (Tm.var (G := .list (.prod .nat .nat) :: glTy :: .list glTy :: G) (.s .z)) env := cx
  have vX2 : VB V (Tm.snd (Tm.var (G := .list (.prod .nat .nat) :: glTy :: .list glTy :: G) (.s .z))) env := ⟨c2, vX⟩
  have vX22 : VB V (Tm.snd (Tm.snd (Tm.var (G := .list (.prod .nat .nat) :: glTy :: .list glTy :: G) (.s .z)))) env := ⟨c22, vX2⟩
  have vk : VB V (Tm.fst (Tm.snd (Tm.var (G := .list (.prod .nat .nat) :: glTy :: .list glTy :: G) (.s .z)))) env :=
    ⟨Nat.le_trans (Found.Pnp3404.cl x.2) c2, vX2⟩
  have vn : VB V (Tm.fst (Tm.snd (Tm.snd (Tm.var (G := .list (.prod .nat .nat) :: glTy :: .list glTy :: G) (.s .z))))) env :=
    ⟨Nat.le_trans (Found.Pnp3404.cl x.2.2) c22, vX22⟩
  have vt : VB V (Tm.snd (Tm.snd (Tm.snd (Tm.var (G := .list (.prod .nat .nat) :: glTy :: .list glTy :: G) (.s .z))))) env :=
    ⟨Nat.le_trans (Found.Pnp3404.cr x.2.2) c22, vX22⟩
  have vE : VB V (ren E wk3) env := Found.Pnp3011.vb_ren V E wk3 r env (agree_wk3 (a := .list (.prod .nat .nat)) (b := glTy) (c := .list glTy) r acc x tl) hE
  have eEb : den (EbT (Tm.fst (Tm.snd (Tm.var (G := .list (.prod .nat .nat) :: glTy :: .list glTy :: G) (.s .z))))
      (Tm.snd (Tm.snd (Tm.snd (Tm.var (.s .z))))) (ren E wk3)) env = LibAccLayerDeg.Eb x.2.1 x.2.2.2 (den E r) :=
    (den_EbT _ _ _ env).trans (congrArg (LibAccLayerDeg.Eb x.2.1 x.2.2.2) eE)
  have eBP : den (BPT (Tm.fst (Tm.snd (Tm.snd (Tm.var (G := .list (.prod .nat .nat) :: glTy :: .list glTy :: G) (.s .z)))))
      (Tm.fst (Tm.snd (Tm.var (.s .z)))) (Tm.snd (Tm.snd (Tm.snd (Tm.var (.s .z))))) (ren E wk3)) env =
      LibAccLayerNormP.BP x.2.2.1 x.2.1 x.2.2.2 (den E r) :=
    (den_BPT _ _ _ _ env).trans (congrArg (LibAccLayerNormP.BP x.2.2.1 x.2.1 x.2.2.2) eE)
  have hEM' : Nat.le (den (ren E wk3) env) M := Eq.mpr (congrArg (fun y : Nat => Nat.le y M) eE) hEM
  have hpp' : forall i, Nat.le i (den (ren E wk3) env) -> Nat.le (LibAccLucasB.pp (Nat.succ x.2.1) i) M :=
    fun i hi => hpp i (Eq.mp (congrArg (fun y : Nat => Nat.le i y) eE) hi)
  have hd' : forall i, Nat.le i (den (ren E wk3) env) -> Nat.le (LibAccGateDeg.dE x.2.1 i) M :=
    fun i hi => hd i (Eq.mp (congrArg (fun y : Nat => Nat.le i y) eE) hi)
  have vEb := Found.Pnp3507.vb_EbT M V h3 hV8 _ _ _ env vk vt vE htM htk hkM hEM' hpp' hd'
  have vBP := Found.Pnp3507.vb_BPT M V h3 h8 _ _ _ _ env vn vk vt vE h8M h8n hb htM htk hkM hEM' hpp' hd'
    (fun j hj => hpw j (Eq.mp (congrArg (fun y : Nat => Nat.le j y) eEb) hj))
  refine ⟨hc, ⟨?_, vEb, vBP⟩, Nat.le_trans (Found.Pnp3154.code_tail (.prod .nat .nat) _ acc) hc⟩
  show (cV (vc (.prod .nat .nat) (den (EbT (Tm.fst (Tm.snd (Tm.var (G := .list (.prod .nat .nat) :: glTy :: .list glTy :: G) (.s .z))))
      (Tm.snd (Tm.snd (Tm.snd (Tm.var (.s .z))))) (ren E wk3)) env,
    den (BPT (Tm.fst (Tm.snd (Tm.snd (Tm.var (G := .list (.prod .nat .nat) :: glTy :: .list glTy :: G) (.s .z)))))
      (Tm.fst (Tm.snd (Tm.var (.s .z)))) (Tm.snd (Tm.snd (Tm.snd (Tm.var (.s .z))))) (ren E wk3)) env))).length <= V
  rw [eEb, eBP]
  exact Found.Pnp3159.pairN M V h3 _ _ hEb hBP

end Found.Pnp3509

#print axioms Found.Pnp3509.vb_bdOfT
