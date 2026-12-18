/-
  T330 piece 1587. found/Pnp1587 -- loading the pre-check window (route (a)-2, PNP_MAP note 91
  progress 224): the record loop keeps the supply, the width and the node in registers of its own
  window, while the pre-checks (CntChk2At, Pnp1586; OffChkAt, Pnp1583) want them in R' + 12, R' + 5 and
  R' + 6 of a separate window R'. CoLoadAt copies the three sources a12, a5, a6 there (CopyAt, Pnp1294,
  temporary t). coload_run: the three targets hold the source values, the sources and t are as before,
  and every register other than the three targets and t is kept.

  CoLoadAt, coload_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1586

namespace Found.Pnp1587

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1294 (CopyAt copy_run app_nil2)

structure CoLoadAt (q : List IIns) (o a12 a5 a6 R t b1 b2 e : Nat) : Prop where
  c12 : CopyAt q o a12 (R + 12) t b1
  c5 : CopyAt q b1 a5 (R + 5) t b2
  c6 : CopyAt q b2 a6 (R + 6) t e

theorem sy {a b : Nat} (h : Nat.beq a b = false) : Nat.beq b a = false := Found.Pnp404.beq_symm _ _ h

theorem coload_run (xs : List (List Bool)) (q : List IIns) (o a12 a5 a6 R t b1 b2 e : Nat)
    (he : CoLoadAt q o a12 a5 a6 R t b1 b2 e)
    (o12 : a12 < R \/ R + 16 <= a12) (o5 : a5 < R \/ R + 16 <= a5) (o6 : a6 < R \/ R + 16 <= a6)
    (oT : t < R \/ R + 16 <= t)
    (n12 : Nat.beq a12 t = false) (n5 : Nat.beq a5 t = false) (n6 : Nat.beq a6 t = false)
    (m512 : Nat.beq a5 a12 = false) (m612 : Nat.beq a6 a12 = false) (m65 : Nat.beq a6 a5 = false)
    (l12 l5 l6 : List Bool) (x : Nat -> List Bool)
    (h12 : x a12 = l12) (h5 : x a5 = l5) (h6 : x a6 = l6) (hT : x t = [])
    (z12 : x (R + 12) = []) (z5 : x (R + 5) = []) (z6 : x (R + 6) = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x e y /\
      y (R + 12) = l12 /\ y (R + 5) = l5 /\ y (R + 6) = l6 /\ y t = [] /\
      y a12 = l12 /\ y a5 = l5 /\ y a6 = l6 /\
      (forall i, Nat.beq i (R + 12) = false -> Nat.beq i (R + 5) = false -> Nat.beq i (R + 6) = false ->
        Nat.beq i t = false -> Nat.beq i a12 = false -> Nat.beq i a5 = false -> Nat.beq i a6 = false ->
        y i = x i) := by
  have w : forall X c, Nat.ble (c + 1) 16 = true -> (X < R \/ R + 16 <= X) -> Nat.beq X (R + c) = false :=
    fun X c hc hX => Found.Pnp1418.fr16 R X c hc hX
  have tR : forall c, Nat.ble (c + 1) 16 = true -> Nat.beq (R + c) t = false := fun c hc => sy (w t c hc oT)
  have bR := Found.Pnp1418.beqR
  -- supply
  obtain ⟨N1, y1, _, R1, a1, c1, t1, k1⟩ := copy_run xs q o a12 (R + 12) t b1 he.c12 n12 (tR 12 rfl)
    (w a12 12 rfl o12) (sy (w a12 12 rfl o12)) (sy n12) l12 [] x h12 z12 hT
  have p5 : y1 a5 = l5 := by rw [k1 a5 m512 (w a5 12 rfl o5) n5]; exact h5
  have p6 : y1 a6 = l6 := by rw [k1 a6 m612 (w a6 12 rfl o6) n6]; exact h6
  have q5 : y1 (R + 5) = [] := by
    rw [k1 (R + 5) (sy (w a12 5 rfl o12)) (bR R 5 12 rfl) (tR 5 rfl)]; exact z5
  have q6 : y1 (R + 6) = [] := by
    rw [k1 (R + 6) (sy (w a12 6 rfl o12)) (bR R 6 12 rfl) (tR 6 rfl)]; exact z6
  -- width
  obtain ⟨N2, y2, _, R2, a2, c2, t2, k2⟩ := copy_run xs q b1 a5 (R + 5) t b2 he.c5 n5 (tR 5 rfl)
    (w a5 5 rfl o5) (sy (w a5 5 rfl o5)) (sy n5) l5 [] y1 p5 q5 t1
  have r6 : y2 a6 = l6 := by rw [k2 a6 m65 (w a6 5 rfl o6) n6]; exact p6
  have s6 : y2 (R + 6) = [] := by rw [k2 (R + 6) (sy (w a5 6 rfl o5)) (bR R 6 5 rfl) (tR 6 rfl)]; exact q6
  -- node
  obtain ⟨N3, y3, _, R3, a3, c3, t3, k3⟩ := copy_run xs q b2 a6 (R + 6) t e he.c6 n6 (tR 6 rfl)
    (w a6 6 rfl o6) (sy (w a6 6 rfl o6)) (sy n6) l6 [] y2 r6 s6 t2
  refine ⟨N1 + (N2 + N3), y3, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 R3),
    ?_, ?_, ?_, t3, ?_, ?_, a3, ?_⟩
  · rw [k3 (R + 12) (sy (w a6 12 rfl o6)) (bR R 12 6 rfl) (tR 12 rfl),
      k2 (R + 12) (sy (w a5 12 rfl o5)) (bR R 12 5 rfl) (tR 12 rfl), c1, app_nil2]
  · rw [k3 (R + 5) (sy (w a6 5 rfl o6)) (bR R 5 6 rfl) (tR 5 rfl), c2, app_nil2]
  · rw [c3, app_nil2]
  · rw [k3 a12 (sy m612) (w a12 6 rfl o12) n12, k2 a12 (sy m512) (w a12 5 rfl o12) n12]; exact a1
  · rw [k3 a5 (sy m65) (w a5 6 rfl o5) n5]; exact a2
  · intro i i12 i5 i6 iT ia12 ia5 ia6
    rw [k3 i ia6 i6 iT, k2 i ia5 i5 iT, k1 i ia12 i12 iT]

end Found.Pnp1587

#print axioms Found.Pnp1587.sy
#print axioms Found.Pnp1587.coload_run
