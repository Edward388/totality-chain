/-
  T330 piece 3383. found/Pnp3383 -- chain 3, step 18t-11h-20p: code lengths of compiled slots.
  The value bound of the compiler term crT needs the length of the code of its value. Here the code of one relative wire
  with index at most B has length at most wB B (wire_le), the code of a gate kind whose numbers are at most G (and G >= 3
  for the tag) has length at most gB G (gk_le), the code of one slot with time at most T, kind bounded by G and at most k
  wires of index at most B has length at most sB T G B k (slot_le), and a list of at most S such slots has code length at
  most S (2 sB + 2) + 2 (slots_le). The bounds are kept as nested sums, linear in T, G, B and k.
    * enc_le, wB, wire_le, GKle, gB, gk_le, sB, slot_le, wires_le, slots_le.
  CIC dependence: none.
-/
import found.Pnp3380
import found.Pnp3336
import found.Pnp3090
import found.Pnp2999
import found.Pnp2599
namespace Found.Pnp3383
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3332 (WR SR)
open Found.Pnp3334 (wrTy srTy encSR)
open Found.Pnp3304 (gkTy encGK)
open LibAccLayerC (GK)

theorem enc_le (x y : List Bool) (a b : Nat) (hx : x.length <= a) (hy : y.length <= b) : (enc x y).length <= a + a + 2 + b := by
  rw [Found.Owf140.enc_len]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hx hx) 2) hy

/-- the code bound of a wire. -/
def wB (B : Nat) : Nat := ((6 * B + 2) + (6 * B + 2) + 2 + 8) + ((6 * B + 2) + (6 * B + 2) + 2 + 8) + 2 + 8

/-- **a wire of index at most B has code length at most wB B.** -/
theorem wire_le (B : Nat) (w : WR) (h : w.1.1 <= B) : (cV (vc wrTy w)).length <= wB B :=
  enc_le _ _ _ _ (enc_le _ _ _ _ (Found.Pnp2999.cvN_le _ _ h) (Found.Pnp2999.cvB_le _)) (Found.Pnp2999.cvB_le _)

/-- the numbers of a gate kind are at most G. -/
def GKle (G : Nat) : GK -> Prop
  | .andK => True
  | .orK => True
  | .passK => True
  | .modK p e => p <= G /\ e <= G

/-- the code bound of a gate kind. -/
def gB (G : Nat) : Nat := (6 * G + 2) + (6 * G + 2) + 2 + ((6 * G + 2) + (6 * G + 2) + 2 + (6 * G + 2))

theorem gk3 (G : Nat) (t a b : Nat) (ht : t <= G) (ha : a <= G) (hb : b <= G) :
    (cV (vc gkTy (t, (a, b)))).length <= gB G :=
  enc_le _ _ _ _ (Found.Pnp2999.cvN_le _ _ ht)
    (enc_le _ _ _ _ (Found.Pnp2999.cvN_le _ _ ha) (Found.Pnp2999.cvN_le _ _ hb))

/-- **a gate kind bounded by G has code length at most gB G.** -/
theorem gk_le (G : Nat) (hG : 3 <= G) : forall g : GK, GKle G g -> (cV (vc gkTy (encGK g))).length <= gB G
  | .andK, _ => gk3 G 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  | .orK, _ => gk3 G 1 0 0 (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_succ 2))) hG)
      (Nat.zero_le _) (Nat.zero_le _)
  | .passK, _ => gk3 G 2 0 0 (Nat.le_trans (Nat.le_succ 2) hG) (Nat.zero_le _) (Nat.zero_le _)
  | .modK _ _, h => gk3 G 3 _ _ hG h.1 h.2

/-- **a list of at most k wires of index at most B.** -/
theorem wires_le (B k : Nat) (ws : List WR) (hw : forall w, List.Mem w ws -> w.1.1 <= B) (hk : ws.length <= k) :
    (cV (vcL (vc wrTy) ws)).length <= k * (2 * wB B + 2) + 2 :=
  Nat.le_trans (Found.Pnp3090.vcL_le (vc wrTy) (wB B) ws (fun w hm => wire_le B w (hw w hm)))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 2)

/-- the code bound of a slot. -/
def sB (T G B k : Nat) : Nat := (6 * T + 2) + (6 * T + 2) + 2 + (gB G + gB G + 2 + (k * (2 * wB B + 2) + 2))

/-- **a slot with time at most T, kind bounded by G and at most k wires of index at most B.** -/
theorem slot_le (T G B k : Nat) (hG : 3 <= G) (s : SR) (ht : s.1 <= T) (hg : GKle G s.2.1)
    (hw : forall w, List.Mem w s.2.2 -> w.1.1 <= B) (hk : s.2.2.length <= k) :
    (cV (vc srTy (encSR s))).length <= sB T G B k :=
  enc_le _ _ _ _ (Found.Pnp2999.cvN_le _ _ ht) (enc_le _ _ _ _ (gk_le G hG s.2.1 hg) (wires_le B k s.2.2 hw hk))

/-- **a list of at most S such slots.** -/
theorem slots_le (T G B k S : Nat) (hG : 3 <= G) (ss : List SR)
    (hs : forall s, List.Mem s ss -> s.1 <= T /\ GKle G s.2.1 /\ (forall w, List.Mem w s.2.2 -> w.1.1 <= B) /\ s.2.2.length <= k)
    (hS : ss.length <= S) :
    (cV (vcL (vc srTy) (ss.map encSR))).length <= S * (2 * sB T G B k + 2) + 2 := by
  have hm : forall x, List.Mem x (ss.map encSR) -> (cV (vc srTy x)).length <= sB T G B k := fun x hx => by
    have ⟨s, hs1, hs2⟩ := Found.Pnp2599.mem_map' encSR x ss hx
    rw [hs2]
    exact slot_le T G B k hG s (hs s hs1).1 (hs s hs1).2.1 (hs s hs1).2.2.1 (hs s hs1).2.2.2
  exact Nat.le_trans (Found.Pnp3090.vcL_le (vc srTy) _ _ hm)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_eq (Found.Pnp3088.map_len encSR ss)) hS)) 2)

end Found.Pnp3383

#print axioms Found.Pnp3383.enc_le
#print axioms Found.Pnp3383.wire_le
#print axioms Found.Pnp3383.gk3
#print axioms Found.Pnp3383.gk_le
#print axioms Found.Pnp3383.wires_le
#print axioms Found.Pnp3383.slot_le
#print axioms Found.Pnp3383.slots_le
