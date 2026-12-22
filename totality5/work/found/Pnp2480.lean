/-
  T330 piece 2480. found/Pnp2480 -- W37 tool (b'), step 3: Sig3Lang has exponentially large F_3 Walsh support.
  Walls avoided: W44 (exact; no approximation), W41, W8, and the parity trap (parity is inside the exact class, IP is
  not; Pnp2479 projects IP, not parity). If the truth table of a decider L of Sig3Lang on input length N = |tI m W| is,
  over F_3, a sum of B characters of its N input bits, then 4^m <= B + 1 (sig3_sparse): the projection of Pnp2479
  turns it into a sum of B characters for IP of m pairs (Pnp2478.sumF_sub), which needs 4^m - 1 (Pnp2475.ip_rank).
  Hence a formula of the exact class (MOD_3 / MOD_9 gates of any fan-in, AND / OR / MOD_2 of bounded fan-in over
  MOD_2 of AND atoms, Pnp2466-2477) that decides Sig3Lang on that length has bnd >= 4^m - 1 (sig3_cf, sig3_cg), with
  N polynomial in m (N = |tI m W|, 2m + 4 <= 2^W).
    * SR, AllSR, AllL, AllC, lst, asg_lst, chiF_lt, sumF_lt, chiF_pt, sumF_pt, tv_fill, ipB_congr, ipN_ipB, sr_app,
      sr_cst, sr_tCl, sr_tCnf, allL_sh, allC_sh, allC_chain, allC_iT, sr_tI, sr_get, range_of, Sparse, ip_emb, sig3_sparse, sig3_cf,
      sig3_cg.
  CIC dependence: none.
-/
import found.Pnp2479
import found.Pnp2478
import lib.Semi
namespace Found.Pnp2480
set_option autoImplicit false
open Found.Pnp815 (evA)
open Found.Pnp2466
open Found.Pnp2466.Z3
open LibAccBinCnf (TLit fillB fill)
open LibAccMcsp (mapB)
open LibAccSig3Bin (Sig3Lang encSig3 shiftF)
open LibAccEwAF2 (asgB)
open Found.Pnp2468 (chiF emb tab tab_congr shx)
open Found.Pnp2469 (E sumF)
open Found.Pnp2475 (dbl ipB ipT tab_ip ip_rank tab_pm)
open Found.Pnp2478 (tv RangeOK mapSub sumF_sub len_sub)
open Found.Pnp2479 (ipN chainI iT tI fill_tI sig3_ip)

def SR (n : Nat) : Sum Bool Nat -> Prop
  | Sum.inl _ => True
  | Sum.inr p => p < n

def AllSR (n : Nat) : List (Sum Bool Nat) -> Prop
  | [] => True
  | s :: t => SR n s /\ AllSR n t

def AllL (n : Nat) : List TLit -> Prop
  | [] => True
  | l :: c => SR n l.1 /\ AllL n c

def AllC (n : Nat) : List (List TLit) -> Prop
  | [] => True
  | c :: T => AllL n c /\ AllC n T

/-- The first k values of x as a list. -/
def lst (x : Nat -> Bool) : Nat -> List Bool
  | 0 => []
  | k + 1 => x 0 :: lst (shx x) k

theorem asg_lst : forall (k : Nat) (x : Nat -> Bool) (i : Nat), i < k -> asgB (lst x k) i = x i
  | 0, _, _, h => nomatch h
  | _ + 1, _, 0, _ => rfl
  | k + 1, x, i + 1, h => asg_lst k (shx x) i (Nat.lt_of_succ_lt_succ h)

theorem chiF_lt : forall (n : Nat) (S x y : Nat -> Bool), (forall i, i < n -> x i = y i) -> chiF n S x = chiF n S y
  | 0, _, _, _, _ => rfl
  | n + 1, S, x, y, h => by
    show zmul (cond (S 0) (Found.Pnp2468.pm (x 0)) a1) (chiF n (Found.Pnp2466.sh S) (shx x)) =
      zmul (cond (S 0) (Found.Pnp2468.pm (y 0)) a1) (chiF n (Found.Pnp2466.sh S) (shx y))
    rw [h 0 (Nat.succ_pos n), chiF_lt n _ (shx x) (shx y) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

theorem sumF_lt (n : Nat) (x y : Nat -> Bool) (h : forall i, i < n -> x i = y i) :
    forall L : List (Prod Z3 (Nat -> Bool)), sumF n L x = sumF n L y
  | [] => rfl
  | q :: L => by
    show zadd (zmul q.1 (chiF n q.2 x)) (sumF n L x) = zadd (zmul q.1 (chiF n q.2 y)) (sumF n L y)
    rw [chiF_lt n q.2 x y h, sumF_lt n x y h L]

theorem sumF_pt (n : Nat) (x y : Nat -> Bool) (h : forall i, x i = y i) (L : List (Prod Z3 (Nat -> Bool))) :
    sumF n L x = sumF n L y := sumF_lt n x y (fun i _ => h i) L

theorem tv_fill (z : Nat -> Bool) (t : List (Sum Bool Nat)) (i : Nat) :
    asgB (fill z t) i = tv z (LibAccSatLb.getT t i) := by
  rw [Found.Pnp2464.asg_fill, LibAccSatLb.ev_tbit]
  cases LibAccSatLb.getT t i <;> rfl

theorem ipB_congr : forall (k : Nat) (f g : Nat -> Bool), (forall j, j < dbl k -> f j = g j) -> ipB k f = ipB k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    show xor (f 0 && f 1) (ipB k (shx (shx f))) = xor (g 0 && g 1) (ipB k (shx (shx g)))
    have l0 : 0 < dbl k + 1 + 1 := Nat.succ_pos _
    have l1 : 1 < dbl k + 1 + 1 := Nat.succ_lt_succ (Nat.succ_pos _)
    rw [h 0 l0, h 1 l1, ipB_congr k (shx (shx f)) (shx (shx g))
      (fun j hj => h (j + 2) (Nat.succ_lt_succ (Nat.succ_lt_succ hj)))]

theorem ipN_ipB (xs : Nat -> Bool) : forall (k r : Nat), ipN xs r k = ipB k (fun j => xs (r + j))
  | 0, _ => rfl
  | k + 1, r => by
    show xor (xs r && xs (r + 1)) (ipN xs (r + 2) k) = xor (xs (r + 0) && xs (r + 1)) (ipB k (shx (shx (fun j => xs (r + j)))))
    rw [ipN_ipB xs k (r + 2)]
    have e : ipB k (fun j => xs (r + 2 + j)) = ipB k (shx (shx (fun j => xs (r + j)))) :=
      ipB_congr k _ _ (fun j _ => by
        show xs (r + 2 + j) = xs (r + (j + 2))
        have e2 : r + 2 + j = r + (j + 2) := by lib_nat
        rw [e2])
    rw [e]; rfl

theorem sr_app (n : Nat) : forall a b : List (Sum Bool Nat), AllSR n a -> AllSR n b -> AllSR n (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, sr_app n a b ha.2 hb⟩

theorem sr_cst (n : Nat) : forall l : List Bool, AllSR n (LibAccBinCnf.cst l)
  | [] => True.intro
  | _ :: l => ⟨True.intro, sr_cst n l⟩

theorem sr_tCl (n W : Nat) : forall c : List TLit, AllL n c -> AllSR n (LibAccBinCnf.tClB W c)
  | [], _ => ⟨True.intro, True.intro⟩
  | _ :: c, h => ⟨True.intro, sr_app n _ _ ⟨h.1, sr_cst n _⟩ (sr_tCl n W c h.2)⟩

theorem sr_tCnf (n W : Nat) : forall T : List (List TLit), AllC n T -> AllSR n (LibAccBinCnf.tCnfB W T)
  | [], _ => ⟨True.intro, True.intro⟩
  | c :: T, h => ⟨True.intro, sr_app n _ _ (sr_tCl n W c h.1) (sr_tCnf n W T h.2)⟩

theorem allL_sh (n : Nat) : forall c : List TLit, AllL n c -> AllL n (mapB LibAccSig3Bin.shT c)
  | [], _ => True.intro
  | _ :: c, h => ⟨h.1, allL_sh n c h.2⟩

theorem allC_sh (n : Nat) : forall T : List (List TLit), AllC n T -> AllC n (mapB (mapB LibAccSig3Bin.shT) T)
  | [], _ => True.intro
  | c :: T, h => ⟨allL_sh n c h.1, allC_sh n T h.2⟩

theorem allC_chain (n : Nat) : forall (k r q : Nat), r + k + k <= n -> AllC n (chainI r q k)
  | 0, _, _, _ => ⟨⟨True.intro, True.intro⟩, True.intro⟩
  | k + 1, r, q, h => by
    have h1 : r + 1 < n := by
      have e : r + (k + 1) + (k + 1) = r + 1 + 1 + (k + k) := by lib_nat
      have h' := h
      rw [e] at h'
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_add_right _ _) h')
    have h0 : r < n := Nat.lt_trans (Nat.lt_succ_self r) h1
    have hr : r + 2 + k + k <= n := by
      have e : r + 2 + k + k = r + (k + 1) + (k + 1) := by lib_nat
      rw [e]; exact h
    exact ⟨⟨True.intro, h0, True.intro⟩, ⟨True.intro, h1, True.intro⟩, ⟨True.intro, h0, h1, True.intro⟩,
      ⟨True.intro, True.intro, True.intro, True.intro⟩, ⟨True.intro, True.intro, True.intro, True.intro⟩,
      ⟨True.intro, True.intro, True.intro, True.intro⟩, ⟨True.intro, True.intro, True.intro, True.intro⟩,
      allC_chain n k (r + 2) (q + 2) hr⟩

theorem allC_iT (m : Nat) : AllC (dbl m) (iT m) :=
  ⟨⟨True.intro, True.intro⟩, ⟨True.intro, True.intro⟩, ⟨True.intro, True.intro⟩,
    allC_chain (dbl m) m 0 2 (dbl_le m)⟩
  where dbl_le : forall m : Nat, 0 + m + m <= dbl m
    | 0 => Nat.le_refl 0
    | m + 1 => by
      have e : 0 + (m + 1) + (m + 1) = 0 + m + m + 1 + 1 := by lib_nat
      rw [e]; exact Nat.succ_le_succ (Nat.succ_le_succ (dbl_le m))

theorem sr_tI (m W : Nat) : AllSR (dbl m) (tI m W) :=
  sr_app _ _ _ (sr_cst _ _) (sr_tCnf _ W _ (allC_sh _ _ (allC_iT m)))

theorem sr_get (n : Nat) : forall (t : List (Sum Bool Nat)) (i : Nat), AllSR n t -> SR n (LibAccSatLb.getT t i)
  | [], i, _ => by cases i <;> exact True.intro
  | _ :: _, 0, h => h.1
  | _ :: t, i + 1, h => sr_get n t i h.2

theorem range_of (n : Nat) : forall (N : Nat) (τ : Nat -> Sum Bool Nat), (forall i, SR n (τ i)) -> RangeOK n N τ
  | 0, _, _ => True.intro
  | N + 1, τ, h => by
    refine ⟨?_, range_of n N (fun i => τ (i + 1)) (fun i => h (i + 1))⟩
    have h0 := h 0
    revert h0
    cases τ 0 with
    | inl _ => intro _; exact True.intro
    | inr p => intro hp; exact hp

/-- The table of a decider, as F_3 characters of its N input bits. -/
def Sparse (L : List Bool -> Bool) (N : Nat) (Ls : List (Prod Z3 (Nat -> Bool))) : Prop :=
  forall y : List Bool, y.length = N -> emb (L y) = sumF N Ls (asgB y)

/-- **The projected table**: IP of m pairs, as F_3 characters of its 2m bits. -/
theorem ip_emb (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : m + m + 4 <= 2 ^ W) (Ls : List (Prod Z3 (Nat -> Bool))) (hs : Sparse L (tI m W).length Ls)
    (x : Nat -> Bool) :
    emb (ipB m x) = sumF (dbl m) (mapSub (tI m W).length (LibAccSatLb.getT (tI m W)) Ls) x := by
  have hz : forall j, j < dbl m -> asgB (lst x (dbl m)) j = x j := fun j hj => asg_lst (dbl m) x j hj
  have h1 : ipB m x = ipN (asgB (lst x (dbl m))) 0 m := by
    rw [ipN_ipB]
    exact ipB_congr m _ _ (fun j hj => by rw [Nat.zero_add]; exact (hz j hj).symm)
  have h2 : ipN (asgB (lst x (dbl m))) 0 m = L (fill (asgB (lst x (dbl m))) (tI m W)) := by
    have sp := sig3_ip (asgB (lst x (dbl m))) m W hW
    rw [fill_tI]
    cases e : ipN (asgB (lst x (dbl m))) 0 m with
    | true => exact ((hL _).2 (sp.2 e)).symm
    | false =>
      cases hl : L (encSig3 W (shiftF (Found.Pnp2464.fC (asgB (lst x (dbl m))) (iT m)))) with
      | false => rfl
      | true =>
        have q := sp.1 ((hL _).1 hl)
        rw [e] at q
        exact Bool.noConfusion q
  rw [h1, h2, hs (fill (asgB (lst x (dbl m))) (tI m W)) (LibAccNechCount.len_map _ _),
    sumF_pt _ _ _ (fun i => tv_fill (asgB (lst x (dbl m))) (tI m W) i),
    sumF_sub (dbl m) _ _ _ (range_of _ _ _ (fun i => sr_get _ _ i (sr_tI m W)))]
  exact sumF_lt _ _ _ hz _

/-- **Sig3Lang has exponentially large F_3 Walsh support**: a decider whose table on length |tI m W| is a sum of
  B characters has 4^m <= B + 1. -/
theorem sig3_sparse (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : m + m + 4 <= 2 ^ W) (Ls : List (Prod Z3 (Nat -> Bool))) (hs : Sparse L (tI m W).length Ls) :
    2 ^ dbl m <= Ls.length + 1 := by
  have e := tab_pm (dbl m) _ (fun x => ipB m x) (fun x => ip_emb L hL m W hW Ls hs x)
  rw [tab_ip] at e
  have r := ip_rank m _ e.symm
  rw [show ((a1, E) :: mapSub (tI m W).length (LibAccSatLb.getT (tI m W)) Ls).length =
    (mapSub (tI m W).length (LibAccSatLb.getT (tI m W)) Ls).length + 1 from rfl, len_sub] at r
  exact r

/-- **Sig3Lang against the class CF** (MOD_3/AND/OR/NOT over bottom MOD_2 gates). -/
theorem sig3_cf (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : m + m + 4 <= 2 ^ W) (f : Found.Pnp2469.CF) (hv : Found.Pnp2469.VC (tI m W).length f)
    (hf : forall y : List Bool, y.length = (tI m W).length -> evA (asgB y) (Found.Pnp2469.toAF f) = L y) :
    2 ^ dbl m <= Found.Pnp2469.bnd f + 1 :=
  Nat.le_trans (sig3_sparse L hL m W hW _ (fun y hy => by rw [← hf y hy]; exact Found.Pnp2469.rep_ok _ _ f hv))
    (Nat.succ_le_succ (Found.Pnp2469.rep_len f))

/-- **Sig3Lang against formulas over sparse atoms** (Pnp2471; MOD_9 Pnp2476, MOD_2 Pnp2477, MOD_2 of AND Pnp2472). -/
theorem sig3_cg (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : m + m + 4 <= 2 ^ W) (f : Found.Pnp2471.CG) (hv : Found.Pnp2471.VG (tI m W).length f)
    (hf : forall y : List Bool, y.length = (tI m W).length -> evA (asgB y) (Found.Pnp2471.toAG f) = L y) :
    2 ^ dbl m <= Found.Pnp2471.bndG f + 1 :=
  Nat.le_trans (sig3_sparse L hL m W hW _ (fun y hy => by rw [← hf y hy]; exact Found.Pnp2471.repG_ok _ _ f hv))
    (Nat.succ_le_succ (Found.Pnp2471.repG_len f))

end Found.Pnp2480

#print axioms Found.Pnp2480.asg_lst
#print axioms Found.Pnp2480.chiF_lt
#print axioms Found.Pnp2480.sumF_lt
#print axioms Found.Pnp2480.sumF_pt
#print axioms Found.Pnp2480.tv_fill
#print axioms Found.Pnp2480.ipB_congr
#print axioms Found.Pnp2480.ipN_ipB
#print axioms Found.Pnp2480.sr_app
#print axioms Found.Pnp2480.sr_cst
#print axioms Found.Pnp2480.sr_tCl
#print axioms Found.Pnp2480.sr_tCnf
#print axioms Found.Pnp2480.allL_sh
#print axioms Found.Pnp2480.allC_sh
#print axioms Found.Pnp2480.allC_chain
#print axioms Found.Pnp2480.allC_iT
#print axioms Found.Pnp2480.sr_tI
#print axioms Found.Pnp2480.sr_get
#print axioms Found.Pnp2480.range_of
#print axioms Found.Pnp2480.ip_emb
#print axioms Found.Pnp2480.sig3_sparse
#print axioms Found.Pnp2480.sig3_cf
#print axioms Found.Pnp2480.sig3_cg
