/-
  T330 piece 2283. found/Pnp2283 -- on positions inside the proof string the bitwise reads are the block reads.

  Skipping the first j prover sections is dropping the sum of their lengths (skip_dr). If every position
  of a range lies inside the string, reading the range bit by bit is taking that many bits after dropping
  (tk_dr_in). So inside the string the bitwise oracle read rdTb is rdT, and the bitwise prover read rdPb at
  offset o is rdPv on the string with o bits dropped (rdTb_in, rdPb_in). Hence a bitwise block Abb whose
  positions all lie inside the string is the block Ablk (abb_in), and the bitwise verifier Qb accepts
  whenever the flat AND test of the blocks Ablk accepts and every position of qposB lies inside the
  proof string (qb_yes).
    * skip_dr, tk_dr_in, rdTb_in, rdPb_in, abb_in, flat_congr, qb_yes.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2282

namespace Found.Pnp2283

set_option autoImplicit false

open DetChain
open Found.Pnp2217 (nthB)
open Found.Pnp2242 (tkL drL)
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (valF decP sR sR_front)
open Found.Pnp2265 (blkA flatA)
open Found.Pnp2268 (len_decV)
open Found.Pnp2270 (drL_add addr rdT)
open Found.Pnp2273 (skipF)
open Found.Pnp2274 (Lsec rdPv)
open Found.Pnp2276 (sR_congr Ablk)
open Found.Pnp2278 (posR drL_cons rdTb)
open Found.Pnp2279 (mem_app_l mem_app_r mem_map_of qpts oA_agree)
open Found.Pnp2280 (mem_flat_map upto mem_upto rdPb Abb bpos)
open Found.Pnp2282 (slc1 slc2 slc3 bB bR bH qposV len_bR len_slices Qb qposB)

theorem skip_dr (L : Nat -> Nat) : forall (j s : Nat) (pi : List Bool), skipF L j s pi = drL (sR (fun i => L (s + i)) j) pi
  | 0, _, _ => rfl
  | j + 1, s, pi => by
    show skipF L j (s + 1) (drL (L s) pi) = _
    rw [skip_dr L j (s + 1) (drL (L s) pi), <- drL_add, sR_front]
    have e : sR (fun i => L (s + 1 + i)) j = sR (fun i => L (s + (i + 1))) j :=
      sR_congr _ _ (fun i => congrArg L (Nat.add_right_comm s 1 i |>.trans (Nat.add_assoc s i 1))) j
    rw [e, Nat.add_comm (sR (fun i => L (s + (i + 1))) j) (L s)]
    rfl

theorem tk_dr_in : forall (s p : Nat) (pi : List Bool), (forall i, i ∈ posR p s -> i < pi.length) ->
    tkL s (drL p pi) = (posR p s).map (nthB pi)
  | 0, _, _, _ => rfl
  | s + 1, p, pi, h => by
    rw [drL_cons p pi (h p (List.Mem.head _))]
    show nthB pi p :: tkL s (drL (p + 1) pi) = nthB pi p :: (posR (p + 1) s).map (nthB pi)
    rw [tk_dr_in s (p + 1) pi (fun i hi => h i (List.Mem.tail _ hi))]

variable {R : Type} (K : CRing R)

theorem rdTb_in (deq : R -> Bool) (d : R) (els : List R) (f : Nat) (pi : List Bool) (x : List R)
    (h : forall i, i ∈ posR (valF (addr K deq f els x) * f) f -> i < pi.length) :
    rdTb K deq d els f pi x = rdT K deq d els f pi x := by
  show decP d els _ = decP d els (tkL f (drL (valF (addr K deq f els x) * f) pi))
  rw [tk_dr_in f _ pi h]

theorem rdPb_in (deq : R -> Bool) (d : R) (els : List R) (f m B o : Nat) (pi : List Bool) (beta pre : List R)
    (h : forall i, i ∈ posR ((o + sR (fun i => Lsec f m B (0 + i)) pre.length) +
      valF (addr K deq f els (beta ++ pre)) * nbits f B) (nbits f B) -> i < pi.length) :
    rdPb K deq d els f m B o pi beta pre = rdPv K deq d els f m B (drL o pi) beta pre := by
  have e : (valF (addr K deq f els (beta ++ pre)) * nbits f B + sR (fun i => Lsec f m B (0 + i)) pre.length) + o =
      (o + sR (fun i => Lsec f m B (0 + i)) pre.length) + valF (addr K deq f els (beta ++ pre)) * nbits f B :=
    (Nat.add_comm _ _).trans ((congrArg (fun t => o + t) (Nat.add_comm _ _)).trans (Nat.add_assoc _ _ _).symm)
  show decV (decP d els) f B _ = decV (decP d els) f B (tkL (nbits f B) (drL (valF (addr K deq f els (beta ++ pre)) * nbits f B)
    (skipF (Lsec f m B) pre.length 0 (drL o pi))))
  rw [skip_dr, <- drL_add, <- drL_add, e, tk_dr_in _ _ pi h]

/-- A bitwise block whose positions lie inside the string is the block read. -/
theorem abb_in (deq : R -> Bool) (inv : R -> R) (d : R) (els : List R) (f : Nat) (ts : List R) (o dv m : Nat)
    (cs : List ((List R -> R) × List (List R -> R))) (pi : List Bool) (b r h : List R) (hr : r.length = m)
    (hp : forall i, i ∈ bpos K deq els f ts o dv m cs b r h -> i < pi.length) :
    Abb K deq inv d els f ts o dv m cs pi b r h = Ablk K deq inv d els f ts o dv m cs pi b r h :=
  oA_agree K deq inv _ _ ts dv m cs _ _ b r h hr
    (fun x hx => rdTb_in K deq d els f pi x (fun i hi => hp i (mem_app_l i _ _
      (mem_flat_map (fun x => posR (valF (addr K deq f els x) * f) f) i x hi _ hx))))
    (fun j hj => rdPb_in K deq d els f m (dv + 1) o pi b _ (fun i hi => hp i (mem_app_r i _
      (mem_flat_map (fun j => posR ((o + sR (fun i => Lsec f m (dv + 1) (0 + i)) (Found.Pnp2264.tkR j r).length) +
        valF (addr K deq f els (b ++ Found.Pnp2264.tkR j r)) * nbits f (dv + 1)) (nbits f (dv + 1))) i j hi _ (mem_upto m j hj)) _)))

/-- Two flat AND tests whose blocks agree on positions and on random points of the right length agree. -/
theorem flat_congr (F m1 m2 m3 : Nat) (A1 A2 A3 B1 B2 B3 : List R -> List R -> List R -> Bool)
    (P1 P2 P3 : List R -> List R -> List R -> List Nat) (G : Nat -> Prop)
    (h1 : forall b r h, r.length = m1 -> (forall i, i ∈ P1 b r h -> G i) -> A1 b r h = B1 b r h)
    (h2 : forall b r h, r.length = m2 -> (forall i, i ∈ P2 b r h -> G i) -> A2 b r h = B2 b r h)
    (h3 : forall b r h, r.length = m3 -> (forall i, i ∈ P3 b r h -> G i) -> A3 b r h = B3 b r h)
    (v : List R) (hv : v.length = ((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1)))
    (hp : forall i, i ∈ qposV F m1 m2 m3 P1 P2 P3 v -> G i) :
    flatA F m1 m2 m3 A1 A2 A3 v = flatA F m1 m2 m3 B1 B2 B3 v := by
  have L := len_slices F m1 m2 m3 v hv
  have e1 := h1 _ _ _ (len_bR F m1 _ L.1) (fun i hi => hp i (mem_app_l i _ _ hi))
  have e2 := h2 _ _ _ (len_bR F m2 _ L.2.1) (fun i hi => hp i (mem_app_r i _ (mem_app_l i _ _ hi) _))
  have e3 := h3 _ _ _ (len_bR F m3 _ L.2.2) (fun i hi => hp i (mem_app_r i _ (mem_app_r i _ hi _) _))
  show (A1 (bB m1 (slc1 F m1 m2 v)) (bR m1 (slc1 F m1 m2 v)) (bH m1 (slc1 F m1 m2 v)) &&
      (A2 (bB m2 (slc2 F m1 m2 v)) (bR m2 (slc2 F m1 m2 v)) (bH m2 (slc2 F m1 m2 v)) &&
        A3 (bB m3 (slc3 F m1 m2 v)) (bR m3 (slc3 F m1 m2 v)) (bH m3 (slc3 F m1 m2 v)))) =
    (B1 (bB m1 (slc1 F m1 m2 v)) (bR m1 (slc1 F m1 m2 v)) (bH m1 (slc1 F m1 m2 v)) &&
      (B2 (bB m2 (slc2 F m1 m2 v)) (bR m2 (slc2 F m1 m2 v)) (bH m2 (slc2 F m1 m2 v)) &&
        B3 (bB m3 (slc3 F m1 m2 v)) (bR m3 (slc3 F m1 m2 v)) (bH m3 (slc3 F m1 m2 v))))
  rw [e1, e2, e3]

/-- The bitwise verifier accepts when the block-read test accepts and all read positions are inside pi. -/
theorem qb_yes (deq : R -> Bool) (inv : R -> R) (d : R) (els : List R) (f : Nat) (ts : List R) (F : Nat)
    (o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 : Nat) (cs1 cs2 cs3 : List ((List R -> R) × List (List R -> R)))
    (r pi : List Bool)
    (hA : flatA F m1 m2 m3 (Ablk K deq inv d els f ts o1 dv1 m1 cs1 pi) (Ablk K deq inv d els f ts o2 dv2 m2 cs2 pi)
      (Ablk K deq inv d els f ts o3 dv3 m3 cs3 pi) (decV (decP d els) f (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) r) = true)
    (hp : forall i, i ∈ qposB K deq d els f ts F o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 cs1 cs2 cs3 r -> i < pi.length) :
    Qb K deq inv d els f ts F o1 dv1 m1 o2 dv2 m2 o3 dv3 m3 cs1 cs2 cs3 r pi = true :=
  (flat_congr F m1 m2 m3 _ _ _ _ _ _ _ _ _ (fun i => i < pi.length)
    (fun b r h hr hq => abb_in K deq inv d els f ts o1 dv1 m1 cs1 pi b r h hr hq)
    (fun b r h hr hq => abb_in K deq inv d els f ts o2 dv2 m2 cs2 pi b r h hr hq)
    (fun b r h hr hq => abb_in K deq inv d els f ts o3 dv3 m3 cs3 pi b r h hr hq)
    _ (len_decV _ _ _ r) hp).trans hA

end Found.Pnp2283

#print axioms Found.Pnp2283.skip_dr
#print axioms Found.Pnp2283.tk_dr_in
#print axioms Found.Pnp2283.rdTb_in
#print axioms Found.Pnp2283.rdPb_in
#print axioms Found.Pnp2283.abb_in
#print axioms Found.Pnp2283.flat_congr
#print axioms Found.Pnp2283.qb_yes
