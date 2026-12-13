/-
  T330 piece 1191. found/Pnp1191 -- the whole pre-check (route (a)-2, PNP_MAP note 91 progress 14,
  step (s4c): after pre_common of Pnp1190 the nested loops spend sp T Z m from the |s| ones on 57.
  If |s| = sp T Z m + e, the run reaches Ex within B8 + Kn m sp + 2 + e + 1 steps with 57 cleared,
  the level registers back in their state and every other register kept (pre_pass). If |s| is
  below sp T Z m, it reaches Fail within B8 + Af m |s| + Bf m steps, again keeping every other
  register (pre_fail); both bounds are linear in |s| for fixed m).

  oth_out, pre_pass, pre_fail.
    * oth_out, pre_pass, pre_fail.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1190

namespace Found.Pnp1191

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp861 (clr_run)
open Found.Pnp1181 (sp Kn Inv inv_keep nest_spend)
open Found.Pnp1185 (ul vl dist_layout)
open Found.Pnp1189 (Af Bf OutN nest_failB)
open Found.Pnp1190 (PreAt Pre0 Oth B8 oN oK pre_common bg lt62 ul_ge vl_ge)

theorem oth_out (b m j : Nat) (h : Oth b m j) : forall k, k <= m -> OutN (ul b) (vl b) 57 k j
  | 0, hk => ⟨(h.2.2.2.2.2.2.2.2 0 hk).1, (h.2.2.2.2.2.2.2.2 0 hk).2, h.1⟩
  | k + 1, hk => ⟨oth_out b m j h k (Nat.le_of_succ_le hk), (h.2.2.2.2.2.2.2.2 (k + 1) hk).1,
      (h.2.2.2.2.2.2.2.2 (k + 1) hk).2⟩

theorem pre_pass (xs : List (List Bool)) (q : List IIns) (o b m Fail Ex : Nat) (h : PreAt q o b m Fail Ex)
    (hb : 62 <= b) (S p T n e : Nat) (s : List Bool) (hs : nthS xs 0 = some s) (hn : s.length = n)
    (he : sp T (p + S + 2) m + e = n) (x : Nat -> List Bool) (hx : Pre0 b m S p T x) :
    Exists fun N => Exists fun y => N <= B8 n S p T (p + S + 2) m + (Kn m * sp T (p + S + 2) m + 2) + (e + 1) /\
      IRuns xs q N o x Ex y /\
      y 57 = [] /\ y 58 = [] /\ y 59 = [] /\ y 60 = trs (p + S + 2) /\ y 61 = [] /\
      y 53 = trs S /\ y 54 = trs p /\ y 19 = trs T /\ Inv (ul b) (vl b) T (p + S + 2) m y /\
      forall j, Oth b m j -> y j = x j := by
  obtain ⟨N8, y8, b8, R8, y57, y58, y59, y60, y61, y53, y54, y19, iv, k8⟩ := pre_common xs q o b m Fail Ex h hb S p T n s hs hn x hx
  have hL : 57 < b := Nat.lt_of_lt_of_le (lt62 57 rfl) hb
  obtain ⟨N9, y9, b9, R9, y9_57, k9⟩ := (nest_spend xs q 57 Fail (ul b) (vl b) T (p + S + 2) m (oN o m) (oK o m) h.ns
    (dist_layout b 57 hL m)).1 y8 e iv (y57.trans (congrArg trs he.symm))
  obtain ⟨y, R, y_57, k⟩ := clr_run xs q (oK o m) 57 Ex h.c2 (y9 57) y9 rfl
  have kk : forall j, Nat.beq j 57 = false -> y j = y8 j := fun j hj => (k j hj).trans (k9 j hj)
  refine ⟨N8 + N9 + ((y9 57).length + 1), y, ?_, iruns_seq xs q _ _ o (oK o m) Ex x y9 y
      (iruns_seq xs q N8 N9 o (oN o m) (oK o m) x y8 y9 R8 R9) R, y_57,
    (kk 58 rfl).trans y58, (kk 59 rfl).trans y59, (kk 60 rfl).trans y60, (kk 61 rfl).trans y61,
    (kk 53 rfl).trans y53, (kk 54 rfl).trans y54, (kk 19 rfl).trans y19, ?_, ?_⟩
  · rw [y9_57, Found.Pnp868.len_trs]
    exact Nat.add_le_add_right (Nat.add_le_add b8 b9) _
  · refine inv_keep (ul b) (vl b) T (p + S + 2) 57 57 57 m ?_ ?_ ?_ ?_ y8 y iv (fun j a _ _ => kk j a)
    · intro j _
      have a1 := bg b (ul b j) 57 hb (lt62 57 rfl) (ul_ge b j)
      have a2 := bg b (vl b j) 57 hb (lt62 57 rfl) (vl_ge b j)
      exact ⟨a1, a1, a2, a2⟩
    · exact bg b (ul b 0) 57 hb (lt62 57 rfl) (ul_ge b 0)
    · exact bg b (vl b 0) 57 hb (lt62 57 rfl) (vl_ge b 0)
    · intro j _
      exact ⟨bg b (ul b j) 57 hb (lt62 57 rfl) (ul_ge b j), bg b (vl b j) 57 hb (lt62 57 rfl) (vl_ge b j)⟩
  · intro j hj
    exact (kk j hj.1).trans (k8 j hj)

theorem pre_fail (xs : List (List Bool)) (q : List IIns) (o b m Fail Ex : Nat) (h : PreAt q o b m Fail Ex)
    (hb : 62 <= b) (S p T n : Nat) (s : List Bool) (hs : nthS xs 0 = some s) (hn : s.length = n)
    (hlt : n < sp T (p + S + 2) m) (x : Nat -> List Bool) (hx : Pre0 b m S p T x) :
    Exists fun N => Exists fun y => N <= B8 n S p T (p + S + 2) m + (Af m * n + Bf m) /\
      IRuns xs q N o x Fail y /\ forall j, Oth b m j -> y j = x j := by
  obtain ⟨N8, y8, b8, R8, y57, _, _, _, _, _, _, _, iv, k8⟩ := pre_common xs q o b m Fail Ex h hb S p T n s hs hn x hx
  have hL : 57 < b := Nat.lt_of_lt_of_le (lt62 57 rfl) hb
  obtain ⟨N9, y, b9, R9, k9⟩ := nest_failB xs q 57 Fail (ul b) (vl b) T (p + S + 2) m (oN o m) (oK o m) h.ns
    (dist_layout b 57 hL m) y8 n iv y57 hlt
  exact ⟨N8 + N9, y, Nat.add_le_add b8 b9, iruns_seq xs q N8 N9 o (oN o m) Fail x y8 y R8 R9,
    fun j hj => (k9 j (oth_out b m j hj m (Nat.le_refl m))).trans (k8 j hj)⟩

end Found.Pnp1191

#print axioms Found.Pnp1191.oth_out
#print axioms Found.Pnp1191.pre_pass
#print axioms Found.Pnp1191.pre_fail
