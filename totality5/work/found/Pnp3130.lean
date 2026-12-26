/-
  T330 piece 3130. found/Pnp3130 -- chain 3, step C3-7 s4 (TLA9f-15, route R2): the seed search with the value-list
  irreducibility test. seedI is seedT of Pnp3074 with the Frobenius test replaced by irrBT (Pnp3128) on the candidate:
  it returns the first candidate of l passing irrBN (den_seedI). A found seed passes irrBN and lies in l (seedI_ok), so
  it is irreducible over F_p (seedI_irr, by Pnp3121.irrBN_sound); and over the full candidate list vecs (vl allZN) n
  the search always finds one (seedI_found: window 4's exists_irr gives an irreducible list over F_p of length n, its
  value list lies in vecs (vl allZN) n by AccQElems.mem_vecs and Pnp3118.mapV_vecs).
    * T1, seedI, den_seedI, seedI_ok, seedI_some, mem_mapV, seedI_found, AllLtL, lt_vecs, seedI_irr.
  CIC dependence: none.
-/
import found.Pnp3128
import found.Pnp3121
import found.Pnp3074
namespace Found.Pnp3130
set_option autoImplicit false
open DetChain LibRing LibMod
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren den_wk1)
open Found.Pnp3070 (findS findT SFd den_findT find_ok find_some)
open Found.Pnp3074 (wk fS agree_fS)
open Found.Pnp3116 (vl)
open Found.Pnp3118 (irrBN mapV mapV_vecs)
open Found.Pnp3128 (irrBT den_irrBT LN)
open LibAccQElems (vecs mem_vecs)

section
variable {G : List Ty}

/-- the irreducibility test with the candidate as variable 0. -/
def T1 (E : Tm G LN) (p : Tm G .nat) : Tm (LN :: G) .bool := irrBT (wk E) (.var .z) (wk p)

/-- the seed search with the irreducibility test. -/
def seedI (E : Tm G LN) (p : Tm G .nat) (l : Tm G (.list LN)) (d : Tm G LN) : Tm G SFd :=
  findT l d (ren (T1 E p) fS)

theorem T1_val (q : Nat) (E : Tm G LN) (p : Tm G .nat) (r : Env G) (hp : den p r = q + 1) (c : List Nat) :
    den (T1 E p) (Env.cons (t := LN) c r) = irrBN q (den E r) c := by
  unfold T1
  rw [den_irrBT q (wk E) (.var .z) (wk p) (Env.cons (t := LN) c r) ((den_wk1 LN p r c).trans hp)]
  rw [show den (wk E) (Env.cons (t := LN) c r) = den E r from den_wk1 LN E r c]
  rfl

/-- **the search returns the first candidate passing irrBN.** -/
theorem den_seedI (q : Nat) (E : Tm G LN) (p : Tm G .nat) (l : Tm G (.list LN)) (d : Tm G LN) (r : Env G)
    (hp : den p r = q + 1) :
    den (seedI E p l d) r = findS (fun c => irrBN q (den E r) c) (den d r) (den l r) :=
  den_findT l d _ r _ (fun s c tl =>
    (den_ren (T1 E p) fS (Env.cons (t := LN) c r) _ (agree_fS r c s tl)).trans (T1_val q E p r hp c))

theorem seedI_ok (q : Nat) (E : Tm G LN) (p : Tm G .nat) (l : Tm G (.list LN)) (d : Tm G LN) (r : Env G)
    (hp : den p r = q + 1) (g : List Nat) (h : den (seedI E p l d) r = (true, g)) :
    irrBN q (den E r) g = true /\ List.Mem g (den l r) := by
  rw [den_seedI q E p l d r hp] at h
  exact find_ok _ _ _ g h

theorem seedI_some (q : Nat) (E : Tm G LN) (p : Tm G .nat) (l : Tm G (.list LN)) (d : Tm G LN) (r : Env G)
    (hp : den p r = q + 1) (g : List Nat) (hg : List.Mem g (den l r)) (hI : irrBN q (den E r) g = true) :
    (den (seedI E p l d) r).1 = true := by
  rw [den_seedI q E p l d r hp]
  exact find_some _ _ _ g hg hI

end

theorem mem_mapV (q : Nat) {v : List (ZN q)} : forall {V : List (List (ZN q))}, List.Mem v V -> List.Mem (vl q v) (mapV q V)
  | _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ h => List.Mem.tail _ (mem_mapV q h)

/-- **over the full candidate list the search always finds a seed.** -/
theorem seedI_found {G : List Ty} (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (n : Nat) (hn : 1 <= n)
    (E : Tm G LN) (p : Tm G .nat) (l : Tm G (.list LN)) (d : Tm G LN) (r : Env G)
    (hpv : den p r = LibEulerCrit.k m + 1) (hE : den E r = vl (LibEulerCrit.k m) (LibLegSum.allZN m))
    (hl : den l r = vecs (vl (LibEulerCrit.k m) (LibLegSum.allZN m)) n) :
    (den (seedI E p l d) r).1 = true :=
  match LibAccIrrExists.exists_irr (LibFpData.fpData m hp) n hn with
  | ⟨hz, hlen, hb⟩ => by
    have hmem : List.Mem hz (vecs (LibLegSum.allZN m) n) := by
      have := mem_vecs (LibLegSum.allZN m) (LibFpData.fpData m hp).comp hz
      rw [hlen] at this
      exact this
    have hm2 : List.Mem (vl (LibEulerCrit.k m) hz) (den l r) := by
      rw [hl, <- mapV_vecs]
      exact mem_mapV (LibEulerCrit.k m) hmem
    refine seedI_some (LibEulerCrit.k m) E p l d r hpv (vl (LibEulerCrit.k m) hz) hm2 ?_
    rw [hE]
    exact (Found.Pnp3118.vl_irrB (LibEulerCrit.k m) (LibAccFFPoly.bField (LibFpData.fpData m hp)) (LibLegSum.allZN m) hz).symm.trans hb

/-- every vector of a list of value lists has entries below b. -/
def AllLtL (b : Nat) : List (List Nat) -> Prop
  | [] => True
  | v :: V => Found.Pnp3121.AllLt b v /\ AllLtL b V

theorem lt_of_memL (b : Nat) {v : List Nat} : forall {V : List (List Nat)}, AllLtL b V -> List.Mem v V -> Found.Pnp3121.AllLt b v
  | _ :: _, h, List.Mem.head _ => h.1
  | _ :: _, h, List.Mem.tail _ hm => lt_of_memL b h.2 hm

/-- **a found seed is irreducible over F_p** (candidates with entries below p). -/
theorem seedI_irr {G : List Ty} (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m))
    (E : Tm G LN) (p : Tm G .nat) (l : Tm G (.list LN)) (d : Tm G LN) (r : Env G)
    (hpv : den p r = LibEulerCrit.k m + 1) (hE : den E r = vl (LibEulerCrit.k m) (LibLegSum.allZN m))
    (hlt : AllLtL (LibEulerCrit.k m + 1) (den l r)) (g : List Nat) (h : den (seedI E p l d) r = (true, g)) :
    ResField.Irr (znR (LibEulerCrit.k m)) (LibAccFFPoly.bField (LibFpData.fpData m hp))
      (Found.Pnp3121.mkL (LibEulerCrit.k m) g) :=
  match seedI_ok (LibEulerCrit.k m) E p l d r hpv g h with
  | ⟨hI, hm⟩ => Found.Pnp3121.irrBN_sound m hp g (lt_of_memL _ hlt hm) (by rw [<- hE]; exact hI)

end Found.Pnp3130

#print axioms Found.Pnp3130.T1_val
#print axioms Found.Pnp3130.den_seedI
#print axioms Found.Pnp3130.seedI_ok
#print axioms Found.Pnp3130.seedI_some
#print axioms Found.Pnp3130.mem_mapV
#print axioms Found.Pnp3130.seedI_found
#print axioms Found.Pnp3130.lt_of_memL
#print axioms Found.Pnp3130.seedI_irr
