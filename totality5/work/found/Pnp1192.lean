/-
  T330 piece 1192. found/Pnp1192 -- register lengths after the pre-check (route (a)-2, PNP_MAP
  note 91 progress 14, step (s4c): after a passing pre-check every register is at most Z + T
  longer than before; the registers it uses end empty or with T, S, p or Z ones, and the others are
  kept. So the register length bound of the universal check does not grow with the input length.
  lvB decides whether a register is one of the level registers of the nested loops).

  lvB, lv_true, lv_false, inv_get, oth_dec, pre_len.
    * lvB; lv_true, lv_false, inv_get, pre_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1191

namespace Found.Pnp1192

open Found.Pnp810 (trs)
open Found.Pnp1181 (Inv)
open Found.Pnp1185 (ul vl)
open Found.Pnp1190 (Pre0 Oth)

def lvB (b j : Nat) : Nat -> Bool
  | 0 => Nat.beq j (ul b 0) || Nat.beq j (vl b 0)
  | k + 1 => Nat.beq j (ul b (k + 1)) || Nat.beq j (vl b (k + 1)) || lvB b j k

theorem or3 (a c d : Bool) (h : (a || c || d) = true) : a = true \/ c = true \/ d = true := by
  cases a <;> cases c <;> cases d
  · exact absurd h (fun e => Bool.noConfusion e)
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

theorem or2 (a c : Bool) (h : (a || c) = true) : a = true \/ c = true := by
  cases a <;> cases c
  · exact absurd h (fun e => Bool.noConfusion e)
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem lv_true (b j : Nat) : forall m, lvB b j m = true -> Exists fun k => k <= m /\ (j = ul b k \/ j = vl b k)
  | 0, h => by
    cases or2 _ _ h with
    | inl e => exact ⟨0, Nat.le_refl 0, Or.inl (Nat.eq_of_beq_eq_true e)⟩
    | inr e => exact ⟨0, Nat.le_refl 0, Or.inr (Nat.eq_of_beq_eq_true e)⟩
  | m + 1, h => by
    cases or3 _ _ _ h with
    | inl e => exact ⟨m + 1, Nat.le_refl _, Or.inl (Nat.eq_of_beq_eq_true e)⟩
    | inr e =>
      cases e with
      | inl e => exact ⟨m + 1, Nat.le_refl _, Or.inr (Nat.eq_of_beq_eq_true e)⟩
      | inr e =>
        obtain ⟨k, hk, hj⟩ := lv_true b j m e
        exact ⟨k, Nat.le_succ_of_le hk, hj⟩

theorem orf (a c : Bool) (h : (a || c) = false) : a = false /\ c = false := by
  cases a <;> cases c
  · exact ⟨rfl, rfl⟩
  all_goals exact absurd h (fun e => Bool.noConfusion e)

theorem lv_false (b j : Nat) : forall m, lvB b j m = false -> forall k, k <= m ->
    Nat.beq j (ul b k) = false /\ Nat.beq j (vl b k) = false
  | 0, h, k, hk => by
    have e : k = 0 := Nat.le_antisymm hk (Nat.zero_le k)
    rw [e]; exact orf _ _ h
  | m + 1, h, k, hk => by
    have h1 := orf _ _ h
    have h2 := orf _ _ h1.1
    cases Nat.lt_or_ge k (m + 1) with
    | inl lt => exact lv_false b j m h1.2 k (Nat.le_of_lt_succ lt)
    | inr ge =>
      have e : k = m + 1 := Nat.le_antisymm hk ge
      rw [e]; exact h2

theorem inv_get (u v : Nat -> Nat) (T Z : Nat) (y : Nat -> List Bool) : forall m, Inv u v T Z m y ->
    forall k, k <= m -> (y (u k)).length <= Z + T /\ y (v k) = []
  | 0, h, k, hk => by
    have e : k = 0 := Nat.le_antisymm hk (Nat.zero_le k)
    rw [e, h.1, Found.Pnp868.len_trs]
    exact ⟨Nat.le_add_left T Z, h.2⟩
  | m + 1, h, k, hk => by
    cases Nat.lt_or_ge k (m + 1) with
    | inl lt => exact inv_get u v T Z y m h.2 k (Nat.le_of_lt_succ lt)
    | inr ge =>
      have e : k = m + 1 := Nat.le_antisymm hk ge
      rw [e, h.1.1, Found.Pnp868.len_trs]
      exact ⟨Nat.le_add_right Z T, h.1.2⟩

theorem le_zt (l Z T : Nat) (h : l <= Z + T) (a : Nat) : l <= a + (Z + T) := Nat.le_trans h (Nat.le_add_left _ a)

theorem pre_len (b m S p T Z : Nat) (x y : Nat -> List Bool) (hx : Pre0 b m S p T x)
    (y57 : y 57 = []) (y58 : y 58 = []) (y59 : y 59 = []) (y60 : y 60 = trs Z) (y61 : y 61 = [])
    (y53 : y 53 = trs S) (y54 : y 54 = trs p) (y19 : y 19 = trs T) (iv : Inv (ul b) (vl b) T Z m y)
    (k : forall j, Oth b m j -> y j = x j) : forall j, (y j).length <= (x j).length + (Z + T) := by
  intro j
  have z0 : forall (l : List Bool) (c : Nat), l = [] -> l.length <= c := fun l c e => by
    rw [e]; exact Nat.zero_le _
  cases e57 : Nat.beq j 57 with
  | true => rw [Nat.eq_of_beq_eq_true e57]; exact z0 _ _ y57
  | false =>
  cases e58 : Nat.beq j 58 with
  | true => rw [Nat.eq_of_beq_eq_true e58]; exact z0 _ _ y58
  | false =>
  cases e59 : Nat.beq j 59 with
  | true => rw [Nat.eq_of_beq_eq_true e59]; exact z0 _ _ y59
  | false =>
  cases e61 : Nat.beq j 61 with
  | true => rw [Nat.eq_of_beq_eq_true e61]; exact z0 _ _ y61
  | false =>
  cases e60 : Nat.beq j 60 with
  | true =>
    rw [Nat.eq_of_beq_eq_true e60, y60, Found.Pnp868.len_trs]
    exact le_zt Z Z T (Nat.le_add_right Z T) _
  | false =>
  cases e53 : Nat.beq j 53 with
  | true =>
    rw [Nat.eq_of_beq_eq_true e53, y53, hx.2.2.2.2.2.1]
    exact Nat.le_add_right _ _
  | false =>
  cases e54 : Nat.beq j 54 with
  | true =>
    rw [Nat.eq_of_beq_eq_true e54, y54, hx.2.2.2.2.2.2.1]
    exact Nat.le_add_right _ _
  | false =>
  cases e19 : Nat.beq j 19 with
  | true =>
    rw [Nat.eq_of_beq_eq_true e19, y19, hx.2.2.2.2.2.2.2.1]
    exact Nat.le_add_right _ _
  | false =>
  cases el : lvB b j m with
  | true =>
    obtain ⟨kk, hk, hj⟩ := lv_true b j m el
    have g := inv_get (ul b) (vl b) T Z y m iv kk hk
    cases hj with
    | inl e => rw [e]; exact le_zt _ Z T g.1 _
    | inr e => rw [e]; exact z0 _ _ g.2
  | false =>
    rw [k j ⟨e57, e58, e59, e60, e61, e53, e54, e19, lv_false b j m el⟩]
    exact Nat.le_add_right _ _

end Found.Pnp1192

#print axioms Found.Pnp1192.or3
#print axioms Found.Pnp1192.or2
#print axioms Found.Pnp1192.lv_true
#print axioms Found.Pnp1192.orf
#print axioms Found.Pnp1192.lv_false
#print axioms Found.Pnp1192.inv_get
#print axioms Found.Pnp1192.le_zt
#print axioms Found.Pnp1192.pre_len
