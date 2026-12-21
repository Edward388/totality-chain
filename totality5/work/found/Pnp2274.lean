/-
  T330 piece 2274. found/Pnp2274 -- the prover tables of one sum-check block inside the proof bit string.

  For a block whose weight has m entries and whose prover lists have B = dv + 1 entries, section i (for
  prefix length i < m) is the list table on keys beta ++ pre of length m + i with value the padded prover
  list at (beta, pre) (secT); the sections follow one another (prv) and have lengths known from the
  parameters (Lsec). The verifier reads the prover list at (beta, pre) by skipping |pre| sections and
  reading the key beta ++ pre (rdPv). In the honest proof this gives the padded honest list (rd_prv). The
  sum-check verifier reads only prefixes shorter than m (accS_congr), so acceptance with the honest prover
  gives acceptance with the lists read from the proof bit string (acc_prv).
    * secT, Lsec, prv, rdPv, len_secT, rd_prv, accS_congr, acc_prv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2273

namespace Found.Pnp2274

set_option autoImplicit false

open DetChain
open Found.Pnp2231 (accS)
open Found.Pnp2252 (Complete)
open Found.Pnp2259 (nbits)
open Found.Pnp2264 (tkR drR tkR_app drR_app)
open Found.Pnp2271 (padE len_padE accS_pad)
open Found.Pnp2272 (tabL rdL)
open Found.Pnp2273 (rd_tabL_app len_tabL secsF skipF skip_at)

variable {R : Type} (K : CRing R)

/-- Section i: the padded prover lists on keys beta ++ pre with |pre| = i. -/
def secT (deq : R -> Bool) (d : R) (els : List R) (f m B : Nat) (Pv : List R -> List R -> List R) (i : Nat) : List Bool :=
  tabL K deq d els f (m + i) (fun key => padE K.zero B (Pv (tkR m key) (drR m key)))

def Lsec (f m B : Nat) (i : Nat) : Nat := 2 ^ nbits f (m + i) * nbits f B

def prv (deq : R -> Bool) (d : R) (els : List R) (f m B : Nat) (Pv : List R -> List R -> List R) : List Bool :=
  secsF (secT K deq d els f m B Pv) m 0

/-- The prover list at (beta, pre) read from the proof bit string. -/
def rdPv (deq : R -> Bool) (d : R) (els : List R) (f m B : Nat) (pi : List Bool) (beta pre : List R) : List R :=
  rdL K deq d els f B (skipF (Lsec f m B) pre.length 0 pi) (beta ++ pre)

theorem len_secT (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (m B : Nat) (Pv : List R -> List R -> List R) (i : Nat) :
    (secT K deq d els f m B Pv i).length = Lsec f m B i :=
  len_tabL K deq hdeq d els hc f hl (m + i) B _ (fun _ => len_padE K.zero B _)

theorem rd_prv (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (m B : Nat) (Pv : List R -> List R -> List R)
    (R0 : List Bool) (beta pre : List R) (hb : beta.length = m) (hp : pre.length < m) :
    rdPv K deq d els f m B (prv K deq d els f m B Pv ++ R0) beta pre = padE K.zero B (Pv beta pre) := by
  cases Nat.le.dest hp with
  | intro k hk =>
    have hm : pre.length + (k + 1) = m := by rw [<- hk]; exact (Nat.add_right_comm pre.length 1 k).symm
    have e : prv K deq d els f m B Pv = secsF (secT K deq d els f m B Pv) (pre.length + (k + 1)) 0 :=
      congrArg (fun t => secsF (secT K deq d els f m B Pv) t 0) hm.symm
    show rdL K deq d els f B (skipF (Lsec f m B) pre.length 0 (prv K deq d els f m B Pv ++ R0)) (beta ++ pre) = _
    rw [e, skip_at _ _ (len_secT K deq hdeq d els hc f hl m B Pv)]
    show rdL K deq d els f B (tabL K deq d els f (m + pre.length) (fun key => padE K.zero B (Pv (tkR m key) (drR m key))) ++ _)
      (beta ++ pre) = _
    rw [rd_tabL_app K deq hdeq d els hc f hl (m + pre.length) B _ (fun _ => len_padE K.zero B _) (beta ++ pre)
      (by rw [Found.Pnp2269.len_app', hb])]
    have e1 : tkR m (beta ++ pre) = beta := by rw [<- hb]; exact tkR_app pre beta
    have e2 : drR m (beta ++ pre) = pre := by rw [<- hb]; exact drR_app pre beta
    rw [e1, e2]

/-- The sum-check verifier reads the prover lists only at prefixes shorter than m. -/
theorem accS_congr (deq : R -> Bool) (d : Nat) : forall (m : Nat) (W : List R -> R) (P P' : List R -> List R) (c : R)
    (rs : List R), (forall pre : List R, pre.length < m -> P pre = P' pre) ->
      accS K deq d m W P c rs = accS K deq d m W P' c rs
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, [], _ => rfl
  | m + 1, W, P, P', c, r :: rs, h => by
    have h0 : P [] = P' [] := h [] (Nat.zero_lt_succ m)
    have ih := accS_congr deq d m (fun xs => W (r :: xs)) (fun pre => P (r :: pre)) (fun pre => P' (r :: pre))
      (LibPoly.ev K (P []) r) rs (fun pre hp => h (r :: pre) (Nat.succ_lt_succ hp))
    show ((Nat.ble (P []).length (d + 1) &&
        deq (K.add (K.add (LibPoly.ev K (P []) K.zero) (LibPoly.ev K (P []) K.one)) (K.neg c))) &&
      accS K deq d m (fun xs => W (r :: xs)) (fun pre => P (r :: pre)) (LibPoly.ev K (P []) r) rs) =
      ((Nat.ble (P' []).length (d + 1) &&
        deq (K.add (K.add (LibPoly.ev K (P' []) K.zero) (LibPoly.ev K (P' []) K.one)) (K.neg c))) &&
      accS K deq d m (fun xs => W (r :: xs)) (fun pre => P' (r :: pre)) (LibPoly.ev K (P' []) r) rs)
    rw [ih, h0]

/-- Acceptance with the honest prover gives acceptance with the lists read from the proof bit string. -/
theorem acc_prv (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (dv m : Nat) (Pv : List R -> List R -> List R)
    (R0 : List Bool) (beta : List R) (hb : beta.length = m) (W : List R -> R) (rs : List R)
    (h : accS K deq dv m W (Pv beta) K.zero rs = true) :
    accS K deq dv m W (rdPv K deq d els f m (dv + 1) (prv K deq d els f m (dv + 1) Pv ++ R0) beta) K.zero rs = true := by
  rw [accS_congr K deq dv m W _ (fun pre => padE K.zero (dv + 1) (Pv beta pre)) K.zero rs
    (fun pre hp => rd_prv K deq hdeq d els hc f hl m (dv + 1) Pv R0 beta pre hb hp)]
  exact accS_pad K deq dv m W (Pv beta) K.zero rs h

end Found.Pnp2274

#print axioms Found.Pnp2274.secT
#print axioms Found.Pnp2274.Lsec
#print axioms Found.Pnp2274.prv
#print axioms Found.Pnp2274.rdPv
#print axioms Found.Pnp2274.len_secT
#print axioms Found.Pnp2274.rd_prv
#print axioms Found.Pnp2274.accS_congr
#print axioms Found.Pnp2274.acc_prv
