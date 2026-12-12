/-
  T330 piece 949. found/Pnp949 -- a record that fails the format test is rejected (route (a)-2,
  route R1: when all w + 2 bits of a record are present, either the record is good (RecG of
  Pnp948) or its pc field has a zero followed by a one, or its pair is 0 then 1; the last two make
  the body of Pnp948 reach Bad).

  shape_dec: bits present at p, ..., p + w - 1 are ones then zeros, or there are d ones, a zero, e
  zeros and a one with d + e + 2 <= w. rec_dec: with all w + 2 bits of record t present, RecG
  holds or BadRec holds. From FInv t with BadRec t the body reaches Bad (fbody_bad); so a record
  with all bits present that is not good is rejected (fbody_rej).
    * Pres, BadF, BadRec; shape_dec, rec_dec, fbody_bad, fbody_rej.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp948
import lib.Semi

namespace Found.Pnp949

open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp850 (dup_run)
open Found.Pnp945 (fld_bad)
open Found.Pnp946 (okP outchk_bad)
open Found.Pnp948 (FldG PairG RecG FInv FmtBodyAt Dst)

def Pres (xs : List (List Bool)) (k p w : Nat) : Prop :=
  forall e, e < w -> Exists fun b => strAt xs k (p + e) = some b

def BadF (xs : List (List Bool)) (k p w : Nat) : Prop :=
  Exists fun d => Exists fun e => Exists fun s => d + (e + 2 + s) = w /\
    (forall j, j < d -> strAt xs k (p + j) = some true) /\ strAt xs k (p + d) = some false /\
    (forall j, j < e -> strAt xs k (p + d + 1 + j) = some false) /\ strAt xs k (p + d + 1 + e) = some true

def BadRec (xs : List (List Bool)) (k w t : Nat) : Prop :=
  BadF xs k (t * (w + 2)) w \/
    (FldG xs k (t * (w + 2)) w /\ strAt xs k (t * (w + 2) + w) = some false /\
      strAt xs k (t * (w + 2) + w + 1) = some true)

theorem shape_dec (xs : List (List Bool)) (k p : Nat) : forall w : Nat, Pres xs k p w ->
    FldG xs k p w \/ BadF xs k p w
  | 0, _ => Or.inl ⟨0, 0, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | w + 1, hP => by
    have hP' : Pres xs k p w := fun e he => hP e (Nat.lt_succ_of_lt he)
    obtain ⟨b, hb⟩ := hP w (Nat.lt_succ_self w)
    cases shape_dec xs k p w hP' with
    | inr hB =>
      obtain ⟨d, e, s, hs, h1, h2, h3, h4⟩ := hB
      exact Or.inr ⟨d, e, s + 1, by rw [← hs]; lib_nat, h1, h2, h3, h4⟩
    | inl hF =>
      obtain ⟨n, m, hnm, ho, hz⟩ := hF
      cases m with
      | zero =>
        cases b with
        | true =>
          refine Or.inl ⟨n + 1, 0, by rw [← hnm], fun e he => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
          cases Nat.lt_or_ge e n with
          | inl lt => exact ho e lt
          | inr ge =>
            have en : e = n := Nat.le_antisymm (Nat.le_of_lt_succ he) ge
            rw [en, show n = w by rw [← hnm]; rfl]; exact hb
        | false =>
          refine Or.inl ⟨n, 1, by rw [← hnm], ho, fun e he => ?_⟩
          have e0 : e = 0 := Nat.le_antisymm (Nat.le_of_lt_succ he) (Nat.zero_le _)
          rw [e0, show p + n + 0 = p + w by rw [← hnm]; rfl]; exact hb
      | succ m =>
        cases b with
        | false =>
          refine Or.inl ⟨n, m + 2, by rw [← hnm]; lib_nat, ho, fun e he => ?_⟩
          cases Nat.lt_or_ge e (m + 1) with
          | inl lt => exact hz e lt
          | inr ge =>
            have em : e = m + 1 := Nat.le_antisymm (Nat.le_of_lt_succ he) ge
            rw [em, show p + n + (m + 1) = p + w by rw [← hnm, Nat.add_assoc]]; exact hb
        | true =>
          refine Or.inr ⟨n, m, 0, by rw [← hnm]; lib_nat, ho, ?_, fun j hj => ?_, ?_⟩
          · have := hz 0 (Nat.zero_lt_succ m)
            rw [Nat.add_zero] at this; exact this
          · have := hz (j + 1) (Nat.succ_lt_succ hj)
            rw [show p + n + 1 + j = p + n + (j + 1) by lib_nat]; exact this
          · rw [show p + n + 1 + m = p + w by rw [← hnm]; lib_nat]; exact hb

theorem rec_dec (xs : List (List Bool)) (k w t : Nat) (hP : Pres xs k (t * (w + 2)) (w + 2)) :
    RecG xs k w t \/ BadRec xs k w t := by
  have hPw : Pres xs k (t * (w + 2)) w := fun e he => hP e (Nat.lt_of_lt_of_le he (Nat.le_add_right w 2))
  obtain ⟨a, ha⟩ := hP w (Nat.lt_of_lt_of_le (Nat.lt_succ_self w) (Nat.le_succ _))
  obtain ⟨b, hb⟩ := hP (w + 1) (Nat.lt_succ_self _)
  have hb' : strAt xs k (t * (w + 2) + w + 1) = some b := by rw [Nat.add_assoc]; exact hb
  cases shape_dec xs k (t * (w + 2)) w hPw with
  | inr hB => exact Or.inr (Or.inl hB)
  | inl hF =>
    cases e : okP a b with
    | true => exact Or.inl ⟨hF, a, b, ha, hb', e⟩
    | false =>
      cases a with
      | true => exact Bool.noConfusion e
      | false =>
        cases b with
        | false => exact Bool.noConfusion e
        | true => exact Or.inr (Or.inr ⟨hF, ha, hb'⟩)

theorem fbody_bad (xs : List (List Bool)) (q : List IIns) (o k i t W a c Bad w s : Nat)
    (h : FmtBodyAt q o k i t W a c Bad) (D : Dst i t W a c) (x : Nat -> List Bool)
    (hI : FInv i t W a c w s x) (hB : BadRec xs k w s) :
    Exists fun N => Exists fun y => IRuns xs q N o x Bad y := by
  obtain ⟨hx, ht, hW, ha, hc⟩ := hI
  obtain ⟨y1, R1, _, W1, _, k1⟩ := dup_run xs q o a W c h.dp D.aW D.ac D.Wc w x ha hc
  have y1i : y1 i = x i := k1 i D.ia D.d3.iW D.ic
  have y1t : y1 t = x t := k1 t D.ta D.d3.tW D.tc
  have y1W : y1 W = trs w := by rw [W1, hW, Found.Pnp785.app_nil']
  cases hB with
  | inl hF =>
    obtain ⟨d, e, s', hs, h1, h2, h3, h4⟩ := hF
    obtain ⟨N2, y2, R2⟩ := fld_bad xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3 e s' d (s * (w + 2)) y1
      (by rw [y1i, hx]) (by rw [y1t, ht]) (by rw [y1W, hs]) h1 h2 h3 h4
    exact ⟨7 * w + 2 + N2, y2, iruns_seq xs q _ _ _ _ _ x y1 y2 R1 R2⟩
  | inr hP =>
    obtain ⟨⟨n, m, hnm, ho, hz⟩, h0, h1⟩ := hP
    obtain ⟨N2, y2, R2, i2, t2, _, _⟩ := Found.Pnp945.ones_ok xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3 m n
      (s * (w + 2)) y1 (by rw [y1i, hx]) (by rw [y1t, ht]) (by rw [y1W, hnm]) ho hz
    have p2 : binV (y2 i) = s * (w + 2) + w := by rw [i2, Nat.add_assoc, hnm]
    obtain ⟨N3, y3, R3⟩ := outchk_bad xs q (o + 26) k i t Bad h.oc D.d3.it (s * (w + 2) + w) h0 h1 y2 p2 t2
    exact ⟨7 * w + 2 + N2 + N3, y3, iruns_seq xs q _ _ _ _ _ x y2 y3 (iruns_seq xs q _ _ _ _ _ x y1 y2 R1 R2) R3⟩

theorem fbody_rej (xs : List (List Bool)) (q : List IIns) (o k i t W a c Bad w s : Nat)
    (h : FmtBodyAt q o k i t W a c Bad) (D : Dst i t W a c) (x : Nat -> List Bool)
    (hI : FInv i t W a c w s x) (hP : Pres xs k (s * (w + 2)) (w + 2)) (hn : RecG xs k w s -> False) :
    Exists fun N => Exists fun y => IRuns xs q N o x Bad y := by
  cases rec_dec xs k w s hP with
  | inl hG => exact absurd hG hn
  | inr hB => exact fbody_bad xs q o k i t W a c Bad w s h D x hI hB

end Found.Pnp949

#print axioms Found.Pnp949.shape_dec
#print axioms Found.Pnp949.rec_dec
#print axioms Found.Pnp949.fbody_bad
#print axioms Found.Pnp949.fbody_rej
