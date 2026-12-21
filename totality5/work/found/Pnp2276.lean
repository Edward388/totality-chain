/-
  T330 piece 2276. found/Pnp2276 -- the proof bit string of the oracle verifier and the yes side on it.

  The proof is piF: the oracle table on points of length n, then the prover sections of the three blocks,
  then any padding. The positions of the blocks are sums of section lengths known from the parameters
  (len_tab, len_secsF, len_prv; the offsets o1 = |tab|, o2 = o1 + |prv1|, o3 = o2 + |prv2|), and dropping o_i
  bits reaches block i (dr_o1, dr_o2, dr_o3). The verifier block Ablk reads the oracle by rdT and the prover
  lists by rdPv after the offset. A block accepts whenever the honest block test accepts (blk_ok: the oracle
  read agrees with the honest oracle at points of length n, oA_congr, and the prover lists read are the
  padded honest lists, acc_prv). With the honest oracle and prover tables of a satisfying assignment every
  random bit string is then accepted (assembled in the next piece).
    * len_tab, sR_congr, len_secsF, piF, Ablk, dr_o1, dr_o2, dr_o3, flat_yesB, blk_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2275

namespace Found.Pnp2276

set_option autoImplicit false

open DetChain
open LibPoly (Dist)
open Found.Pnp8 (cnfv allBits)
open Found.Pnp9 (V)
open Found.Pnp11 (full)
open Found.Pnp2225 (embB)
open Found.Pnp2226 (mleR)
open Found.Pnp2231 (accS)
open Found.Pnp2238 (honest)
open Found.Pnp2240 (Wb)
open Found.Pnp2241 (famL)
open Found.Pnp2242 (tkL drL tk_app dr_app tbOf)
open Found.Pnp2243 (sgnI posI)
open Found.Pnp2245 (clQ famG)
open Found.Pnp2246 (Bt)
open Found.Pnp2248 (usgn upos)
open Found.Pnp2249 (InRange)
open Found.Pnp2250 (pinU fullU)
open Found.Pnp2252 (Complete)
open Found.Pnp2253 (scr)
open Found.Pnp2255 (btCs)
open Found.Pnp2256 (orc_yes)
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (decP sR sR_front)
open Found.Pnp2264 (tkR drR len_tk len_dr)
open Found.Pnp2265 (blkA flatA)
open Found.Pnp2267 (oA)
open Found.Pnp2268 (len_decV)
open Found.Pnp2269 (len_enc len_allB)
open Found.Pnp2270 (flatB tab rdT drL_add allLen_map len_map'')
open Found.Pnp2271 (padE)
open Found.Pnp2273 (len_flatB rd_tab_app secsF)
open Found.Pnp2274 (secT Lsec prv rdPv len_secT acc_prv)
open Found.Pnp2275 (oA_congr)
open Found.Owf140 (app_assoc')

variable {R : Type} (K : CRing R)

theorem len_tab (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (n : Nat) (g : List R -> R) :
    (tab K deq d els f n g).length = 2 ^ nbits f n * f := by
  show (flatB ((allBits (nbits f n)).map (fun u => Found.Pnp2269.encE K deq f els (g (decV (decP d els) f n u))))).length = _
  rw [len_flatB f _ (allLen_map f _ (fun u => len_enc K deq hdeq d els f hl _ (hc _)) _), len_map'', len_allB]

theorem sR_congr (g g' : Nat -> Nat) (h : forall i, g i = g' i) : forall N : Nat, sR g N = sR g' N
  | 0 => rfl
  | N + 1 => by
    show sR g N + g N = sR g' N + g' N
    rw [sR_congr g g' h N, h N]

theorem len_secsF (T : Nat -> List Bool) (L : Nat -> Nat) (hL : forall i, (T i).length = L i) :
    forall (k s : Nat), (secsF T k s).length = sR (fun i => L (s + i)) k
  | 0, _ => rfl
  | k + 1, s => by
    show (T s ++ secsF T k (s + 1)).length = _
    rw [Found.Pnp2269.len_app', hL s, len_secsF T L hL k (s + 1), sR_front]
    show L s + _ = L (s + 0) + _
    rw [Nat.add_zero]
    exact congrArg (fun t => L s + t) (sR_congr _ _ (fun i => by rw [Nat.add_right_comm s 1 i]; rfl) k)

/-- The proof bit string: oracle table, three prover blocks, padding. -/
def piF (deq : R -> Bool) (d : R) (els : List R) (f n : Nat) (O : List R -> R)
    (m1 B1 m2 B2 m3 B3 : Nat) (P1 P2 P3 : List R -> List R -> List R) (pad : List Bool) : List Bool :=
  tab K deq d els f n O ++ (prv K deq d els f m1 B1 P1 ++ (prv K deq d els f m2 B2 P2 ++ (prv K deq d els f m3 B3 P3 ++ pad)))

/-- One verifier block on a proof bit string: oracle by rdT, prover lists after offset o. -/
def Ablk (deq : R -> Bool) (inv : R -> R) (d : R) (els : List R) (f : Nat) (ts : List R) (o dv m : Nat)
    (cs : List ((List R -> R) × List (List R -> R))) (pi : List Bool) : List R -> List R -> List R -> Bool :=
  oA K deq inv (rdT K deq d els f pi) ts dv m cs (fun beta => rdPv K deq d els f m (dv + 1) (drL o pi) beta)

theorem dr_o1 (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (n : Nat) (O : List R -> R)
    (m1 B1 m2 B2 m3 B3 : Nat) (P1 P2 P3 : List R -> List R -> List R) (pad : List Bool) :
    drL (2 ^ nbits f n * f) (piF K deq d els f n O m1 B1 m2 B2 m3 B3 P1 P2 P3 pad) =
      prv K deq d els f m1 B1 P1 ++ (prv K deq d els f m2 B2 P2 ++ (prv K deq d els f m3 B3 P3 ++ pad)) := by
  rw [<- len_tab K deq hdeq d els hc f hl n O]
  exact dr_app _ _

theorem dr_o2 (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (n : Nat) (O : List R -> R)
    (m1 B1 m2 B2 m3 B3 : Nat) (P1 P2 P3 : List R -> List R -> List R) (pad : List Bool) :
    drL (sR (fun i => Lsec f m1 B1 (0 + i)) m1 + 2 ^ nbits f n * f) (piF K deq d els f n O m1 B1 m2 B2 m3 B3 P1 P2 P3 pad) =
      prv K deq d els f m2 B2 P2 ++ (prv K deq d els f m3 B3 P3 ++ pad) := by
  rw [drL_add, dr_o1 K deq hdeq d els hc f hl]
  rw [<- len_secsF _ _ (len_secT K deq hdeq d els hc f hl m1 B1 P1) m1 0]
  exact dr_app _ _

theorem dr_o3 (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (n : Nat) (O : List R -> R)
    (m1 B1 m2 B2 m3 B3 : Nat) (P1 P2 P3 : List R -> List R -> List R) (pad : List Bool) :
    drL (sR (fun i => Lsec f m2 B2 (0 + i)) m2 + (sR (fun i => Lsec f m1 B1 (0 + i)) m1 + 2 ^ nbits f n * f))
      (piF K deq d els f n O m1 B1 m2 B2 m3 B3 P1 P2 P3 pad) = prv K deq d els f m3 B3 P3 ++ pad := by
  rw [drL_add, dr_o2 K deq hdeq d els hc f hl]
  rw [<- len_secsF _ _ (len_secT K deq hdeq d els hc f hl m2 B2 P2) m2 0]
  exact dr_app _ _

theorem flat_yesB (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool)
    (h1 : forall b r h, b.length = m1 -> r.length = m1 -> h.length = F -> A1 b r h = true)
    (h2 : forall b r h, b.length = m2 -> r.length = m2 -> h.length = F -> A2 b r h = true)
    (h3 : forall b r h, b.length = m3 -> r.length = m3 -> h.length = F -> A3 b r h = true)
    (v : List R) (hv : v.length = ((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) :
    flatA F m1 m2 m3 A1 A2 A3 v = true := by
  have bk : forall (m : Nat) (A : List R -> List R -> List R -> Bool),
      (forall b r h, b.length = m -> r.length = m -> h.length = F -> A b r h = true) ->
      forall w : List R, w.length = (F + m) + m -> blkA m A w = true := fun m A hA w hw => by
    have e1 : w.length = m + (F + m) := by rw [hw, Nat.add_comm (F + m) m]
    have e2 : (drR m w).length = m + F := by rw [len_dr m (F + m) w e1, Nat.add_comm]
    exact hA _ _ _ (len_tk m (F + m) w e1) (len_tk m F (drR m w) e2) (len_dr m F (drR m w) e2)
  have hv' : v.length = (((F + m2) + m2) + ((F + m1) + m1)) + ((F + m3) + m3) := by rw [hv, Nat.add_comm]
  have ht := len_tk _ _ v hv'
  have ht' : (tkR (((F + m2) + m2) + ((F + m1) + m1)) v).length = ((F + m1) + m1) + ((F + m2) + m2) := by
    rw [ht, Nat.add_comm]
  have b1 := bk m1 A1 h1 _ (len_tk _ _ _ ht')
  have b2 := bk m2 A2 h2 _ (len_dr _ _ _ ht')
  have b3 := bk m3 A3 h3 _ (len_dr _ _ v hv')
  show (blkA m1 A1 _ && (blkA m2 A2 _ && blkA m3 A3 _)) = true
  rw [b1, b2, b3]
  rfl

/-- A block on the proof bit string accepts whenever the honest block test accepts. -/
theorem blk_ok (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (inv : R -> R) (d : R) (els : List R)
    (hc : Complete els) (f : Nat) (hl : els.length = 2 ^ f) (n : Nat) (ts : List R) (O : List R -> R)
    (pi : List Bool) (hO : forall x, x.length = n -> rdT K deq d els f pi x = O x)
    (o dv m : Nat) (cs : List ((List R -> R) × List (List R -> R))) (Pv : List R -> List R -> List R) (R0 : List Bool)
    (hd : drL o pi = prv K deq d els f m (dv + 1) Pv ++ R0)
    (hacc : forall b r h, b.length = m -> r.length = m -> h.length = n ->
      accS K deq dv m (Wb K (clQ K (fun z => scr K inv O z h ts) cs) b) (Pv b) K.zero r = true) :
    forall b r h, b.length = m -> r.length = m -> h.length = n -> Ablk K deq inv d els f ts o dv m cs pi b r h = true := by
  intro b r h hb hr hh
  show oA K deq inv (rdT K deq d els f pi) ts dv m cs (fun beta => rdPv K deq d els f m (dv + 1) (drL o pi) beta) b r h = true
  rw [oA_congr K n deq inv _ O hO ts dv m cs _ b r h hh, hd]
  exact acc_prv K deq hdeq d els hc f hl dv m Pv R0 b hb _ r (hacc b r h hb hr hh)

end Found.Pnp2276

#print axioms Found.Pnp2276.len_tab
#print axioms Found.Pnp2276.sR_congr
#print axioms Found.Pnp2276.len_secsF
#print axioms Found.Pnp2276.piF
#print axioms Found.Pnp2276.Ablk
#print axioms Found.Pnp2276.dr_o1
#print axioms Found.Pnp2276.dr_o2
#print axioms Found.Pnp2276.dr_o3
#print axioms Found.Pnp2276.flat_yesB
#print axioms Found.Pnp2276.blk_ok
