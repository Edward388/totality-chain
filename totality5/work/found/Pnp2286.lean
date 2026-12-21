/-
  T330 piece 2286. found/Pnp2286 -- every position the bitwise verifier reads lies before the end of the third
  prover section.

  A position read from the oracle at a point of length F lies before 2^(nbits f F) * f, the length of the table
  (the address value is below 2^(nbits f F)). Every queried point has the length of the direction h (len_affL),
  so all oracle reads of a block lie before the table end when h has length F. A prover read at the prefix of
  length j < m lies before o + S(j + 1) <= o + S(m), where S sums the section lengths (sR_mono). So every
  position of a block lies before its offset plus its section total (bpos_lt), and every position of the
  bitwise verifier lies before o3 + S3 when the offsets are laid out in order after the table (qpos_lt).
  Hence the bitwise verifier accepts on any proof string of at least that length on which the block-read test
  accepts (qb_yes_len).
    * pos_lt, sR_mono, mem_app_or, mem_map_inv, mem_flatN, mem_upto_lt, mem_qpts, val_addr_lt, orc_pos_lt,
      prv_pos_lt, len_tkj, bpos_lt, len_bB, len_bH, qpos_lt, qb_yes_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2283

namespace Found.Pnp2286

set_option autoImplicit false

open DetChain
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (valF decP sR)
open Found.Pnp2264 (tkR drR len_tk len_dr)
open Found.Pnp2265 (flatA)
open Found.Pnp2268 (len_decV)
open Found.Pnp2269 (val_lt len_app')
open Found.Pnp2270 (addr len_addr)
open Found.Pnp2274 (Lsec)
open Found.Pnp2275 (len_affL)
open Found.Pnp2276 (Ablk)
open Found.Pnp2278 (posR)
open Found.Pnp2279 (qpts)
open Found.Pnp2280 (flatN upto bpos)
open Found.Pnp2282 (slc1 slc2 slc3 bB bR bH qposV len_bR len_slices Qb qposB)
open Found.Pnp2283 (qb_yes)

theorem pos_lt : forall (s p i : Nat), i ∈ posR p s -> i < p + s
  | 0, _, _, h => nomatch h
  | s + 1, p, i, h => by
    cases h with
    | head => exact Nat.lt_add_of_pos_right (Nat.succ_pos s)
    | tail _ t =>
      have q := pos_lt s (p + 1) i t
      rw [Nat.add_right_comm, Nat.add_assoc] at q
      exact q

theorem sR_mono (g : Nat -> Nat) : forall (m j : Nat), j <= m -> sR g j <= sR g m
  | 0, j, h => by
    cases h
    exact Nat.le_refl _
  | m + 1, j, h => by
    cases Nat.lt_or_ge m j with
    | inl hl =>
      have e : j = m + 1 := Nat.le_antisymm h hl
      rw [e]
      exact Nat.le_refl _
    | inr hg => exact Nat.le_trans (sR_mono g m j hg) (Nat.le_add_right (sR g m) (g m))

theorem mem_app_or {X : Type} (x : X) (B : List X) : forall A : List X, x ∈ A ++ B -> Or (x ∈ A) (x ∈ B)
  | [], h => Or.inr h
  | _ :: A, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ t =>
      cases mem_app_or x B A t with
      | inl a => exact Or.inl (List.Mem.tail _ a)
      | inr b => exact Or.inr b

theorem mem_map_inv {X Y : Type} (F : X -> Y) (y : Y) : forall l : List X, y ∈ l.map F -> exists x, x ∈ l /\ y = F x
  | [], h => nomatch h
  | a :: l, h => by
    have h' : y ∈ F a :: l.map F := h
    cases h' with
    | head => exact Exists.intro a (And.intro (List.Mem.head _) rfl)
    | tail _ t =>
      cases mem_map_inv F y l t with
      | intro x hx => exact Exists.intro x (And.intro (List.Mem.tail _ hx.1) hx.2)

theorem mem_flatN {X : Type} (F : X -> List Nat) (i : Nat) : forall l : List X, i ∈ flatN (l.map F) -> exists x, x ∈ l /\ i ∈ F x
  | [], h => nomatch h
  | a :: l, h => by
    cases mem_app_or i _ (F a) h with
    | inl e => exact Exists.intro a (And.intro (List.Mem.head _) e)
    | inr e =>
      cases mem_flatN F i l e with
      | intro x hx => exact Exists.intro x (And.intro (List.Mem.tail _ hx.1) hx.2)

theorem mem_upto_lt : forall (m j : Nat), j ∈ upto m -> j < m
  | 0, _, h => nomatch h
  | m + 1, j, h => by
    cases h with
    | head => exact Nat.lt_succ_self m
    | tail _ t => exact Nat.lt_succ_of_lt (mem_upto_lt m j t)

variable {R : Type} (K : CRing R)

theorem mem_qpts (ts r h : List R) (x : List R) :
    forall cs : List ((List R -> R) × List (List R -> R)), x ∈ qpts K ts r h cs -> x.length = h.length
  | [], hx => nomatch hx
  | l :: c, hx => by
    cases mem_app_or x _ _ hx with
    | inl e =>
      cases mem_map_inv (fun t => Found.Pnp2252.affL K t (l.2.map (fun g => g r)) h) x ts e with
      | intro t ht => rw [ht.2]; exact len_affL K t _ h
    | inr e => exact mem_qpts ts r h x c e

theorem val_addr_lt (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Found.Pnp2252.Complete els) (f : Nat) (hl : els.length = 2 ^ f) (x : List R) :
    valF (addr K deq f els x) < 2 ^ nbits f x.length := by
  have q := val_lt (addr K deq f els x)
  rw [len_addr K deq hdeq d els hc f hl x] at q
  exact q

theorem orc_pos_lt (v N s i : Nat) (hv : v < N) (hi : i ∈ posR (v * s) s) : i < N * s := by
  have q := pos_lt s (v * s) i hi
  have e : v * s + s = (v + 1) * s := (Nat.succ_mul v s).symm
  rw [e] at q
  exact Nat.lt_of_lt_of_le q (Nat.mul_le_mul_right s hv)

theorem prv_pos_lt (f m B o j v i : Nat) (hj : j < m) (hv : v < 2 ^ nbits f (m + j))
    (hi : i ∈ posR ((o + sR (fun i => Lsec f m B (0 + i)) j) + v * nbits f B) (nbits f B)) :
    i < o + sR (fun i => Lsec f m B (0 + i)) m := by
  have q := pos_lt _ _ i hi
  rw [Nat.add_assoc] at q
  have q2 := Nat.lt_of_lt_of_le q (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul v (nbits f B)).symm)
    (Nat.mul_le_mul_right (nbits f B) hv)) _)
  have e : sR (fun i => Lsec f m B (0 + i)) j + 2 ^ nbits f (m + j) * nbits f B = sR (fun i => Lsec f m B (0 + i)) (j + 1) := by
    show _ = sR (fun i => Lsec f m B (0 + i)) j + Lsec f m B (0 + j)
    rw [Nat.zero_add]
    rfl
  rw [Nat.add_assoc, e] at q2
  exact Nat.lt_of_lt_of_le q2 (Nat.add_le_add_left (sR_mono _ m (j + 1) hj) o)

theorem len_tkj (r : List R) (j m : Nat) (hr : r.length = m) (hj : j < m) : (tkR j r).length = j := by
  cases Nat.le.dest hj with
  | intro k hk =>
    refine len_tk j (1 + k) r ?_
    rw [hr, <- hk]
    exact Nat.add_assoc j 1 k

theorem bpos_lt (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Found.Pnp2252.Complete els) (f : Nat) (hl : els.length = 2 ^ f) (ts : List R) (F o dv m : Nat)
    (cs : List ((List R -> R) × List (List R -> R))) (b r h : List R)
    (hb : b.length = m) (hr : r.length = m) (hh : h.length = F) (ho : 2 ^ nbits f F * f <= o) :
    forall i, i ∈ bpos K deq els f ts o dv m cs b r h -> i < o + sR (fun i => Lsec f m (dv + 1) (0 + i)) m := by
  intro i hi
  cases mem_app_or i _ _ hi with
  | inl e =>
    cases mem_flatN (fun x => posR (valF (addr K deq f els x) * f) f) i _ e with
    | intro x hx =>
      have hxl : x.length = F := (mem_qpts K ts r h x cs hx.1).trans hh
      have hv := val_addr_lt K deq hdeq d els hc f hl x
      rw [hxl] at hv
      exact Nat.lt_of_lt_of_le (orc_pos_lt _ _ f i hv hx.2) (Nat.le_trans ho (Nat.le_add_right o _))
  | inr e =>
    cases mem_flatN (fun j => posR ((o + sR (fun i => Lsec f m (dv + 1) (0 + i)) (tkR j r).length) +
        valF (addr K deq f els (b ++ tkR j r)) * nbits f (dv + 1)) (nbits f (dv + 1))) i _ e with
    | intro j hx =>
      have hj := mem_upto_lt m j hx.1
      have hlj := len_tkj r j m hr hj
      have hv := val_addr_lt K deq hdeq d els hc f hl (b ++ tkR j r)
      rw [len_app', hb, hlj] at hv
      have hi2 := hx.2
      rw [hlj] at hi2
      exact prv_pos_lt f m (dv + 1) o j _ i hj hv hi2

theorem len_bB (F m : Nat) (w : List R) (hw : w.length = (F + m) + m) : (bB m w).length = m :=
  len_tk m (F + m) w (by rw [hw, Nat.add_comm (F + m) m])

theorem len_bH (F m : Nat) (w : List R) (hw : w.length = (F + m) + m) : (bH m w).length = F := by
  have e1 : w.length = m + (F + m) := by rw [hw, Nat.add_comm (F + m) m]
  have e2 : (drR m w).length = m + F := by rw [len_dr m (F + m) w e1, Nat.add_comm]
  exact len_dr m F (drR m w) e2

/-- Every position of the bitwise verifier lies before the end of the third prover section. -/
theorem qpos_lt (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R) (els : List R)
    (hc : Found.Pnp2252.Complete els) (f : Nat) (hl : els.length = 2 ^ f) (ts : List R) (F : Nat)
    (o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 : Nat) (cs1 cs2 cs3 : List ((List R -> R) × List (List R -> R))) (r : List Bool)
    (ho1 : 2 ^ nbits f F * f <= o1) (h12 : o1 + sR (fun i => Lsec f m1 (dv1 + 1) (0 + i)) m1 <= o2)
    (h23 : o2 + sR (fun i => Lsec f m2 (dv2 + 1) (0 + i)) m2 <= o3) :
    forall i, i ∈ qposB K deq d els f ts F o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 cs1 cs2 cs3 r ->
      i < o3 + sR (fun i => Lsec f m3 (dv3 + 1) (0 + i)) m3 := by
  intro i hi
  have L := len_slices F m1 m2 m3 _ (len_decV (decP d els) f (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) r)
  have a2 : o2 <= o3 + sR (fun i => Lsec f m3 (dv3 + 1) (0 + i)) m3 :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right o2 _) h23) (Nat.le_add_right o3 _)
  have ho2 : 2 ^ nbits f F * f <= o2 := Nat.le_trans ho1 (Nat.le_trans (Nat.le_add_right o1 _) h12)
  have ho3 : 2 ^ nbits f F * f <= o3 := Nat.le_trans ho2 (Nat.le_trans (Nat.le_add_right o2 _) h23)
  cases mem_app_or i _ _ hi with
  | inl e =>
    exact Nat.lt_of_lt_of_le (bpos_lt K deq hdeq d els hc f hl ts F o1 dv1 m1 cs1 _ _ _ (len_bB F m1 _ L.1)
      (len_bR F m1 _ L.1) (len_bH F m1 _ L.1) ho1 i e) (Nat.le_trans h12 a2)
  | inr e =>
    cases mem_app_or i _ _ e with
    | inl e2 =>
      exact Nat.lt_of_lt_of_le (bpos_lt K deq hdeq d els hc f hl ts F o2 dv2 m2 cs2 _ _ _ (len_bB F m2 _ L.2.1)
        (len_bR F m2 _ L.2.1) (len_bH F m2 _ L.2.1) ho2 i e2) (Nat.le_trans h23 (Nat.le_add_right o3 _))
    | inr e3 =>
      exact bpos_lt K deq hdeq d els hc f hl ts F o3 dv3 m3 cs3 _ _ _ (len_bB F m3 _ L.2.2)
        (len_bR F m3 _ L.2.2) (len_bH F m3 _ L.2.2) ho3 i e3

/-- The bitwise verifier accepts on a long enough proof string on which the block-read test accepts. -/
theorem qb_yes_len (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (inv : R -> R) (d : R) (els : List R)
    (hc : Found.Pnp2252.Complete els) (f : Nat) (hl : els.length = 2 ^ f) (ts : List R) (F : Nat)
    (o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 : Nat) (cs1 cs2 cs3 : List ((List R -> R) × List (List R -> R))) (r pi : List Bool)
    (ho1 : 2 ^ nbits f F * f <= o1) (h12 : o1 + sR (fun i => Lsec f m1 (dv1 + 1) (0 + i)) m1 <= o2)
    (h23 : o2 + sR (fun i => Lsec f m2 (dv2 + 1) (0 + i)) m2 <= o3)
    (hpi : o3 + sR (fun i => Lsec f m3 (dv3 + 1) (0 + i)) m3 <= pi.length)
    (hA : flatA F m1 m2 m3 (Ablk K deq inv d els f ts o1 dv1 m1 cs1 pi) (Ablk K deq inv d els f ts o2 dv2 m2 cs2 pi)
      (Ablk K deq inv d els f ts o3 dv3 m3 cs3 pi) (decV (decP d els) f (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) r) = true) :
    Qb K deq inv d els f ts F o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 cs1 cs2 cs3 r pi = true :=
  qb_yes K deq inv d els f ts F o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 cs1 cs2 cs3 r pi hA
    (fun i hi => Nat.lt_of_lt_of_le (qpos_lt K deq hdeq d els hc f hl ts F o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 cs1 cs2 cs3 r ho1 h12 h23 i hi) hpi)

end Found.Pnp2286

#print axioms Found.Pnp2286.pos_lt
#print axioms Found.Pnp2286.sR_mono
#print axioms Found.Pnp2286.mem_app_or
#print axioms Found.Pnp2286.mem_map_inv
#print axioms Found.Pnp2286.mem_flatN
#print axioms Found.Pnp2286.mem_upto_lt
#print axioms Found.Pnp2286.mem_qpts
#print axioms Found.Pnp2286.val_addr_lt
#print axioms Found.Pnp2286.orc_pos_lt
#print axioms Found.Pnp2286.prv_pos_lt
#print axioms Found.Pnp2286.len_tkj
#print axioms Found.Pnp2286.bpos_lt
#print axioms Found.Pnp2286.len_bB
#print axioms Found.Pnp2286.len_bH
#print axioms Found.Pnp2286.qpos_lt
#print axioms Found.Pnp2286.qb_yes_len
