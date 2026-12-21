/-
  T330 piece 2254. found/Pnp2254 -- the sum-check verifier that reads the proof oracle by self-correction
  (gap reduction, window 5 side).

  The sum-check verifier accS uses the polynomial W only in its last check, at the random point
  (accS_pt). A verifier reading the table through the oracle O replaces the reader evM P of the clause
  polynomial by the self-corrected reading scr O (with a random direction h, Pnp2253). For every weight and
  random point the two verifiers differ only if some literal read is wrong (clQ_congr), so over (beta, r, h)
  the oracle verifier accepts at most |els|^L times the acceptances of the P-verifier plus
  |els|^m |els|^m |c| |ts| times the number of points where O differs from P (or_sound).
    * accS_pt, cnt_pt, anyC, cnt_anyC, clQ_congr, tsum_sumNG, or_point, or_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2253

namespace Found.Pnp2254

set_option autoImplicit false

open DetChain
open LibPoly (Dist)
open Found.Pnp2228 (sumN cnt PwNe sumN_congr cnt_le)
open Found.Pnp2229 (sumN_mono sumN_const)
open Found.Pnp2231 (accS)
open Found.Pnp2236 (litS)
open Found.Pnp2239 (tsum tsum_mono_len tsum_add tsum_const tsum_mul_r)
open Found.Pnp2240 (Wb)
open Found.Pnp2244 (MP evM DegLe)
open Found.Pnp2245 (clQ)
open Found.Pnp2252 (Complete eqR eqR_t eqR_refl)
open Found.Pnp2253 (scr sc_count)

variable {R : Type} (K : CRing R)

theorem accS_pt (deq : R -> Bool) (d : Nat) : forall (m : Nat) (W W' : List R -> R) (P : List R -> List R) (c : R)
    (rs : List R), rs.length = m -> W' rs = W rs -> accS K deq d m W' P c rs = accS K deq d m W P c rs
  | 0, W, W', _, c, rs, hr, h => by
    cases rs with
    | nil => show deq (K.add c (K.neg (W' []))) = deq (K.add c (K.neg (W []))); rw [h]
    | cons _ _ => exact Nat.noConfusion hr
  | _ + 1, _, _, _, _, [], hr, _ => Nat.noConfusion hr
  | m + 1, W, W', P, c, r :: rs, hr, h => by
    show (_ && accS K deq d m (fun xs => W' (r :: xs)) (fun pre => P (r :: pre)) _ rs) =
      (_ && accS K deq d m (fun xs => W (r :: xs)) (fun pre => P (r :: pre)) _ rs)
    rw [accS_pt deq d m (fun xs => W (r :: xs)) (fun xs => W' (r :: xs)) _ _ rs (Nat.succ.inj hr) h]

theorem cnt_pt (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d m : Nat) (W W' : List R -> R)
    (P : List R -> List R) (c : R) (rs : List R) (hr : rs.length = m) :
    cnt (accS K deq d m W' P c rs) <= cnt (accS K deq d m W P c rs) + cnt (!(eqR K deq (W' rs) (W rs))) := by
  cases he : eqR K deq (W' rs) (W rs) with
  | true =>
    rw [accS_pt K deq d m W W' P c rs hr (eqR_t K deq hdeq _ _ he)]
    exact Nat.le_add_right _ _
  | false => exact Nat.le_trans (cnt_le _) (Nat.le_add_left 1 _)

def anyC {β : Type} (g : β -> Bool) : List β -> Bool
  | [] => false
  | l :: cs => g l || anyC g cs

theorem cnt_anyC {β : Type} (g : β -> Bool) : forall cs : List β, cnt (anyC g cs) <= sumN (fun l => cnt (g l)) cs
  | [] => Nat.le_refl 0
  | l :: cs => by
    show cnt (g l || anyC g cs) <= cnt (g l) + sumN (fun l => cnt (g l)) cs
    cases g l with
    | true => exact Nat.le_add_right 1 _
    | false =>
      show cnt (anyC g cs) <= 0 + sumN (fun l => cnt (g l)) cs
      rw [Nat.zero_add]
      exact cnt_anyC g cs

theorem clQ_congr (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (Q1 Q2 : List R -> R) (x : List R) :
    forall cs : List ((List R -> R) × List (List R -> R)),
    anyC (fun l => !(eqR K deq (Q1 (l.2.map (fun g => g x))) (Q2 (l.2.map (fun g => g x))))) cs = false ->
    clQ K Q1 cs x = clQ K Q2 cs x
  | [], _ => rfl
  | l :: cs, h => by
    have h' : ((!(eqR K deq (Q1 (l.2.map (fun g => g x))) (Q2 (l.2.map (fun g => g x))))) ||
        anyC (fun l => !(eqR K deq (Q1 (l.2.map (fun g => g x))) (Q2 (l.2.map (fun g => g x))))) cs) = false := h
    cases he : eqR K deq (Q1 (l.2.map (fun g => g x))) (Q2 (l.2.map (fun g => g x))) with
    | false => rw [he] at h'; exact Bool.noConfusion h'
    | true =>
      rw [he] at h'
      show K.mul (litS K (l.1 x) (Q1 (l.2.map (fun g => g x)))) (clQ K Q1 cs x) =
        K.mul (litS K (l.1 x) (Q2 (l.2.map (fun g => g x)))) (clQ K Q2 cs x)
      rw [eqR_t K deq hdeq _ _ he, clQ_congr deq hdeq Q1 Q2 x cs h']

theorem tsum_sumNG {β : Type} (els : List R) (m : Nat) (G : β -> List R -> Nat) : forall cs : List β,
    tsum els m (fun x => sumN (fun l => G l x) cs) = sumN (fun l => tsum els m (G l)) cs
  | [] => by
    show tsum els m (fun _ => 0) = 0
    rw [tsum_const, Nat.mul_zero]
  | l :: cs => by
    show tsum els m (fun x => G l x + sumN (fun l => G l x) cs) = tsum els m (G l) + sumN (fun l => tsum els m (G l)) cs
    rw [tsum_add, tsum_sumNG els m G cs]

/-- At one weight and random point: over h, the oracle verifier exceeds the P-verifier by few. -/
theorem or_point (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R) (hc : Complete els) (hp : PwNe els)
    (d L dv m : Nat) (P : MP R L) (hP : DegLe (R := R) d L P) (O : List R -> R) (ts : List R)
    (hd : Dist ts) (hl : ts.length = L * (d + 1) + 1) (hts : forall t, t ∈ ts -> K.mul (inv t) t = K.one)
    (cs : List ((List R -> R) × List (List R -> R))) (hcs : forall l, l ∈ cs -> l.2.length = L)
    (beta : List R) (Pv : List R -> List R) (rs : List R) (hr : rs.length = m) :
    tsum els L (fun h => cnt (accS K deq dv m (Wb K (clQ K (fun z => scr K inv O z h ts) cs) beta) Pv K.zero rs)) <=
      cnt (accS K deq dv m (Wb K (clQ K (evM K L P) cs) beta) Pv K.zero rs) * els.length ^ L +
        cs.length * (ts.length * tsum els L (fun x => cnt (!(eqR K deq (O x) (evM K L P x))))) := by
  have pt : forall h : List R, h.length = L ->
      cnt (accS K deq dv m (Wb K (clQ K (fun z => scr K inv O z h ts) cs) beta) Pv K.zero rs) <=
        cnt (accS K deq dv m (Wb K (clQ K (evM K L P) cs) beta) Pv K.zero rs) +
          sumN (fun l => cnt (!(eqR K deq (scr K inv O (l.2.map (fun g => g rs)) h ts) (evM K L P (l.2.map (fun g => g rs)))))) cs := by
    intro h _
    refine Nat.le_trans (cnt_pt K deq hdeq dv m _ _ Pv K.zero rs hr) (Nat.add_le_add_left ?_ _)
    refine Nat.le_trans ?_ (cnt_anyC _ cs)
    cases ha : anyC (fun l => !(eqR K deq (scr K inv O (l.2.map (fun g => g rs)) h ts) (evM K L P (l.2.map (fun g => g rs))))) cs with
    | true => exact cnt_le _
    | false =>
      show cnt (!(eqR K deq (K.mul (Found.Pnp2227.eqL K beta rs) (clQ K (fun z => scr K inv O z h ts) cs rs))
        (K.mul (Found.Pnp2227.eqL K beta rs) (clQ K (evM K L P) cs rs)))) <= 0
      rw [clQ_congr K deq hdeq _ _ rs cs ha, eqR_refl K deq hdeq]
      exact Nat.le_refl 0
  refine Nat.le_trans (tsum_mono_len els L _ _ pt) ?_
  rw [tsum_add, tsum_const, Nat.mul_comm, tsum_sumNG]
  apply Nat.add_le_add_left
  have e : forall l, l ∈ cs ->
      tsum els L (fun h => cnt (!(eqR K deq (scr K inv O (l.2.map (fun g => g rs)) h ts) (evM K L P (l.2.map (fun g => g rs)))))) <=
        ts.length * tsum els L (fun x => cnt (!(eqR K deq (O x) (evM K L P x)))) := fun l hl' =>
    sc_count K hK h10 inv hinv deq hdeq els hc hp d L P hP O (l.2.map (fun g => g rs)) ts
      (by rw [Found.Pnp2244.len_map']; exact hcs l hl') hd hl hts
  refine Nat.le_trans (mono_mem _ _ cs e) ?_
  rw [sumN_const]
  exact Nat.le_refl _
  where
    mono_mem {β : Type} (f g : β -> Nat) : forall l : List β, (forall x, x ∈ l -> f x <= g x) -> sumN f l <= sumN g l
      | [], _ => Nat.le_refl 0
      | x :: l, h => Nat.add_le_add (h x (List.Mem.head l)) (mono_mem f g l (fun y hy => h y (List.Mem.tail x hy)))

/-- Over (beta, r, h): the oracle verifier accepts at most |els|^L times the P-verifier plus the read errors. -/
theorem or_sound (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R) (hc : Complete els) (hp : PwNe els)
    (d L dv m : Nat) (P : MP R L) (hP : DegLe (R := R) d L P) (O : List R -> R) (ts : List R)
    (hd : Dist ts) (hl : ts.length = L * (d + 1) + 1) (hts : forall t, t ∈ ts -> K.mul (inv t) t = K.one)
    (cs : List ((List R -> R) × List (List R -> R))) (hcs : forall l, l ∈ cs -> l.2.length = L)
    (Pv : List R -> List R -> List R) :
    tsum els m (fun beta => tsum els m (fun rs => tsum els L (fun h =>
        cnt (accS K deq dv m (Wb K (clQ K (fun z => scr K inv O z h ts) cs) beta) (Pv beta) K.zero rs)))) <=
      tsum els m (fun beta => tsum els m (fun rs => cnt (accS K deq dv m (Wb K (clQ K (evM K L P) cs) beta) (Pv beta) K.zero rs))) *
          els.length ^ L +
        els.length ^ m * (els.length ^ m * (cs.length * (ts.length * tsum els L (fun x => cnt (!(eqR K deq (O x) (evM K L P x))))))) := by
  have inner : forall beta : List R, beta.length = m ->
      tsum els m (fun rs => tsum els L (fun h =>
        cnt (accS K deq dv m (Wb K (clQ K (fun z => scr K inv O z h ts) cs) beta) (Pv beta) K.zero rs))) <=
      tsum els m (fun rs => cnt (accS K deq dv m (Wb K (clQ K (evM K L P) cs) beta) (Pv beta) K.zero rs) * els.length ^ L) +
        els.length ^ m * (cs.length * (ts.length * tsum els L (fun x => cnt (!(eqR K deq (O x) (evM K L P x)))))) := by
    intro beta _
    rw [<- tsum_const els _ m, <- tsum_add]
    exact tsum_mono_len els m _ _ (fun rs hr =>
      or_point K hK h10 inv hinv deq hdeq els hc hp d L dv m P hP O ts hd hl hts cs hcs beta (Pv beta) rs hr)
  refine Nat.le_trans (tsum_mono_len els m _ _ inner) ?_
  rw [tsum_add, tsum_const]
  apply Nat.add_le_add_right
  rw [tsum_mul_r]
  exact tsum_mono_len els m _ _ (fun beta _ => Nat.le_of_eq (tsum_mul_r els (els.length ^ L) m
    (fun rs => cnt (accS K deq dv m (Wb K (clQ K (evM K L P) cs) beta) (Pv beta) K.zero rs))).symm)

end Found.Pnp2254

#print axioms Found.Pnp2254.accS_pt
#print axioms Found.Pnp2254.cnt_pt
#print axioms Found.Pnp2254.anyC
#print axioms Found.Pnp2254.cnt_anyC
#print axioms Found.Pnp2254.clQ_congr
#print axioms Found.Pnp2254.tsum_sumNG
#print axioms Found.Pnp2254.or_point
#print axioms Found.Pnp2254.or_sound
