/-
  T330 piece 2864. found/Pnp2864 -- H67 path (i), piece K6f-24f: the gap lower bound in the chain.
  NEx K shrinks as K grows (nex_mono), and a near-linear lower bound for a smaller no-set gives one for a larger
  no-set (nnlp_mono). So by mag_e (Pnp2863), for every k there is K0 such that for every K >= K0 the lower bound
  NoNearLinP (yesG (k+1)) (NEx K) gives S7 (gap_s7). Named form of path (i): LBgap k := for all K,
  NoNearLinP (yesG (k+1)) (NEx K). Then LBgap k gives S7, H67 and O0 (lb_s7, lb_h67, lb_o0): on path (i) the whole
  chain to P != NP rests on this single lower-bound statement, which is a hypothesis of these theorems only.
    * nnlp_mono, nex_mono, gap_s7, LBgap, lb_s7, lb_h67, lb_o0.
  CIC dependence: none.
-/
import found.Pnp2863
import found.Pnp2505
namespace Found.Pnp2864
set_option autoImplicit false
open Found.Pnp2507 (lg)
open Found.Pnp2855 (NEx)
open Found.Pnp2514 (NoNearLinP SizeInP yesG)

theorem nnlp_mono (Y No No' : List Bool -> Prop) (hsub : forall x, No' x -> No x) (h : NoNearLinP Y No') : NoNearLinP Y No :=
  fun c hs => h c (fun N => by
    obtain ⟨C, o, hsz, hD⟩ := hs N
    exact ⟨C, o, hsz, fun x hx => ⟨(hD x hx).1, fun hn => (hD x hx).2 (hsub x hn)⟩⟩)

theorem nex_mono (K K' : Nat) (hK : K ≤ K') (T : List Bool) (h : NEx K' T) : NEx K T :=
  ⟨h.1, fun C o hc hwf ho => h.2 C o (Nat.le_trans hc (Nat.pow_le_pow_right (Nat.succ_pos _) hK)) hwf ho⟩

/-- **For every k there is K0 with: the gap lower bound at any K >= K0 gives S7.** -/
theorem gap_s7 (k : Nat) : Exists fun K0 : Nat => forall K, K0 ≤ K -> NoNearLinP (yesG (k + 1)) (NEx K) -> Found.Pnp2329.S7 := by
  obtain ⟨K0, h⟩ := Found.Pnp2863.mag_e k
  exact ⟨K0, fun K hK hn => h (nnlp_mono _ _ _ (nex_mono K0 K hK) hn)⟩

/-- The lower-bound statement of path (i): near-linear circuits do not separate yesG (k+1) from any NEx K. -/
def LBgap (k : Nat) : Prop := forall K : Nat, NoNearLinP (yesG (k + 1)) (NEx K)

theorem lb_s7 (k : Nat) (h : LBgap k) : Found.Pnp2329.S7 :=
  match gap_s7 k with
  | ⟨K0, g⟩ => g K0 (Nat.le_refl K0) (h K0)

theorem lb_h67 (k : Nat) (h : LBgap k) : Found.Pnp2505.H67 := fun _ => lb_s7 k h

/-- **Path (i): the gap lower bound gives P != NP (O0).** -/
theorem lb_o0 (k : Nat) (h : LBgap k) : Found.Pnp2329.O0 := Found.Pnp2329.o0_of_s7 (lb_s7 k h)

end Found.Pnp2864

#print axioms Found.Pnp2864.nnlp_mono
#print axioms Found.Pnp2864.nex_mono
#print axioms Found.Pnp2864.gap_s7
#print axioms Found.Pnp2864.lb_s7
#print axioms Found.Pnp2864.lb_h67
#print axioms Found.Pnp2864.lb_o0
