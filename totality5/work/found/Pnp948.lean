/-
  T330 piece 948. found/Pnp948 -- the format test of one record (route (a)-2, route R1: the body of
  the format loop copies w into the down counter W, checks the pc field (Pnp945) and the output
  pair (Pnp946)).

  FmtBodyAt: the copy of Pnp850 at o (w from register a into W, spare c; exit o + 7), the field
  loop of Pnp945 at o + 7 (exit o + 26) and the pair test of Pnp946 at o + 26 (exit o + 50).
  RecG holds of record t when its first w bits are ones then zeros and its last two bits are a
  good pair. FInv t x: the position is at t (w + 2), t, W, c are empty, a holds w ones. From FInv t
  with RecG t the body reaches o + 50 with FInv (t + 1) and the registers other than i, t, W, c
  kept (fbody_ok).
    * FldG, PairG, RecG, FInv, FmtBodyAt, Dst; fbody_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp946
import found.Pnp850

namespace Found.Pnp948

open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp945 (FldAt D3 ones_ok)
open Found.Pnp946 (OutChkAt okP outchk_ok)

def FldG (xs : List (List Bool)) (k p w : Nat) : Prop :=
  Exists fun n => Exists fun m => n + m = w /\ (forall e, e < n -> strAt xs k (p + e) = some true) /\
    (forall e, e < m -> strAt xs k (p + n + e) = some false)

def PairG (xs : List (List Bool)) (k p : Nat) : Prop :=
  Exists fun a => Exists fun b => strAt xs k p = some a /\ strAt xs k (p + 1) = some b /\ okP a b = true

def RecG (xs : List (List Bool)) (k w t : Nat) : Prop :=
  FldG xs k (t * (w + 2)) w /\ PairG xs k (t * (w + 2) + w)

def FInv (i t W a c w : Nat) (s : Nat) (x : Nat -> List Bool) : Prop :=
  binV (x i) = s * (w + 2) /\ x t = [] /\ x W = [] /\ x a = trs w /\ x c = []

structure FmtBodyAt (q : List IIns) (o k i t W a c Bad : Nat) : Prop where
  dp : DupAt q o a W c
  fl : FldAt q (o + 7) k i t W (o + 26) Bad
  oc : OutChkAt q (o + 26) k i t Bad

structure Dst (i t W a c : Nat) : Prop where
  d3 : D3 i t W
  aW : Nat.beq a W = false
  ac : Nat.beq a c = false
  Wc : Nat.beq W c = false
  ia : Nat.beq i a = false
  ic : Nat.beq i c = false
  ta : Nat.beq t a = false
  tc : Nat.beq t c = false
  ai : Nat.beq a i = false
  aT : Nat.beq a t = false
  ci : Nat.beq c i = false
  ct : Nat.beq c t = false
  cW : Nat.beq c W = false

theorem fbody_ok (xs : List (List Bool)) (q : List IIns) (o k i t W a c Bad w s : Nat)
    (h : FmtBodyAt q o k i t W a c Bad) (D : Dst i t W a c) (x : Nat -> List Bool)
    (hI : FInv i t W a c w s x) (hG : RecG xs k w s) :
    Exists fun N => Exists fun y => IRuns xs q N o x (o + 50) y /\ FInv i t W a c w (s + 1) y /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r W = false -> Nat.beq r c = false ->
        y r = x r := by
  obtain ⟨hx, ht, hW, ha, hc⟩ := hI
  obtain ⟨⟨n, m, hnm, ho, hz⟩, ⟨pa, pb, hpa, hpb, hok⟩⟩ := hG
  obtain ⟨y1, R1, a1, W1, c1, k1⟩ := dup_run xs q o a W c h.dp D.aW D.ac D.Wc w x ha hc
  have y1i : y1 i = x i := k1 i D.ia D.d3.iW D.ic
  have y1t : y1 t = x t := k1 t D.ta D.d3.tW D.tc
  have y1W : y1 W = trs (n + m) := by rw [W1, hW, Found.Pnp785.app_nil', hnm]
  obtain ⟨N2, y2, R2, i2, t2, W2, k2⟩ := ones_ok xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3 m n (s * (w + 2)) y1
    (by rw [y1i, hx]) (by rw [y1t, ht]) y1W ho hz
  have p2 : binV (y2 i) = s * (w + 2) + w := by rw [i2, Nat.add_assoc, hnm]
  have hpa' : strAt xs k (s * (w + 2) + w) = some pa := hpa
  obtain ⟨N3, y3, R3, i3, t3, k3⟩ := outchk_ok xs q (o + 26) k i t Bad h.oc D.d3.it (s * (w + 2) + w) pa pb hok
    hpa' hpb y2 p2 t2
  have e49 : o + 26 + 24 = o + 50 := by rw [Nat.add_assoc]
  refine ⟨7 * w + 2 + N2 + N3, y3, ?_, ⟨?_, t3, ?_, ?_, ?_⟩, ?_⟩
  · rw [← e49]
    exact iruns_seq xs q _ _ _ _ _ x y2 y3 (iruns_seq xs q _ _ _ _ _ x y1 y2 R1 R2) R3
  · rw [i3, Nat.succ_mul]; exact Nat.add_assoc _ _ _
  · rw [k3 W D.d3.Wi D.d3.Wt]; exact W2
  · rw [k3 a D.ai D.aT, k2 a D.ai D.aT D.aW]; exact a1
  · rw [k3 c D.ci D.ct, k2 c D.ci D.ct D.cW]; exact c1
  · intro r ri rt rW rc
    rw [k3 r ri rt, k2 r ri rt rW]
    cases e : Nat.beq r a with
    | false => exact k1 r e rW rc
    | true =>
      have er : r = a := Nat.eq_of_beq_eq_true e
      rw [er, a1, ha]

end Found.Pnp948

#print axioms Found.Pnp948.fbody_ok
