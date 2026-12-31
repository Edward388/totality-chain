/-
  T330 piece 3268. found/Pnp3268 -- chain 3, step C3-7 s4 (SeedTwo-3): the seed search over the field with two
  elements. Pnp3130 with z2Data (Pnp3266) and irrBN_sound2 (Pnp3267): over the candidate list of all value lists of
  length n >= 1 below 2 the search finds a seed (seedI_found2), and a found seed is irreducible over F_2 (seedI_irr2).
    * seedI_found2, seedI_irr2.
  CIC dependence: none.
-/
import found.Pnp3130
import found.Pnp3267
namespace Found.Pnp3268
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

open Found.Pnp3130
/-- **over the full candidate list the search always finds a seed.** -/
theorem seedI_found2 {G : List Ty} (n : Nat) (hn : 1 <= n)
    (E : Tm G LN) (p : Tm G .nat) (l : Tm G (.list LN)) (d : Tm G LN) (r : Env G)
    (hpv : den p r = 1 + 1) (hE : den E r = vl (1) (Found.Pnp3266.allZ1))
    (hl : den l r = vecs (vl (1) (Found.Pnp3266.allZ1)) n) :
    (den (seedI E p l d) r).1 = true :=
  match LibAccIrrExists.exists_irr (Found.Pnp3266.z2Data) n hn with
  | ⟨hz, hlen, hb⟩ => by
    have hmem : List.Mem hz (vecs (Found.Pnp3266.allZ1) n) := by
      have := mem_vecs (Found.Pnp3266.allZ1) (Found.Pnp3266.z2Data).comp hz
      rw [hlen] at this
      exact this
    have hm2 : List.Mem (vl (1) hz) (den l r) := by
      rw [hl, <- mapV_vecs]
      exact mem_mapV (1) hmem
    refine seedI_some (1) E p l d r hpv (vl (1) hz) hm2 ?_
    rw [hE]
    exact (Found.Pnp3118.vl_irrB (1) (LibAccFFPoly.bField (Found.Pnp3266.z2Data)) (Found.Pnp3266.allZ1) hz).symm.trans hb

/-- every vector of a list of value lists has entries below b. -/
def AllLtL (b : Nat) : List (List Nat) -> Prop
  | [] => True
  | v :: V => Found.Pnp3121.AllLt b v /\ AllLtL b V

/-- **a found seed is irreducible over F_2** (candidates with entries below p). -/
theorem seedI_irr2 {G : List Ty} 
    (E : Tm G LN) (p : Tm G .nat) (l : Tm G (.list LN)) (d : Tm G LN) (r : Env G)
    (hpv : den p r = 1 + 1) (hE : den E r = vl (1) (Found.Pnp3266.allZ1))
    (hlt : Found.Pnp3130.AllLtL (1 + 1) (den l r)) (g : List Nat) (h : den (seedI E p l d) r = (true, g)) :
    ResField.Irr (znR (1)) (LibAccFFPoly.bField (Found.Pnp3266.z2Data))
      (Found.Pnp3121.mkL (1) g) :=
  match seedI_ok (1) E p l d r hpv g h with
  | ⟨hI, hm⟩ => Found.Pnp3267.irrBN_sound2 g (lt_of_memL _ hlt hm) (by rw [<- hE]; exact hI)

end Found.Pnp3268

#print axioms Found.Pnp3268.seedI_found2
#print axioms Found.Pnp3268.seedI_irr2
