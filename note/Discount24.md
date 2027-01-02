# Un techo por vértice para las filas secundarias con 280 marcas

En las cinco filas que almacenan un vector para cada marca, 1 326 de las 1 400 columnas satisfacen el criterio de admisión de `LeafScan16`. Las 102 filas de columna única quedan fuera de este refinamiento. Para una fila de 280 marcas y un vértice, todas las columnas tienen la misma reserva \(R\). Para poder concluir la desigualdad usada en `secondary_paid`, basta el techo común

\[
T=\left\lfloor\frac{U_j R}{120000}\right\rfloor,
\qquad (U_{11},U_{151},U_{207})=(999997184,999975870,999999610).
\]

Esto se sigue multiplicando la desigualdad de coste por 120 000 y usando \(U_j\le999999980\). El cambio relaja las cotas por columna de `GroupedCaps18`. Esta ruta requiere aplicar el techo común directamente al criterio de pago final. Para contrastar el criterio original más fuerte se conserva el cálculo completo de `later24.py`.

Sean \(A\) la base sin la tarifa alta, \(P\) el máximo de esa tarifa y \(a_i\le P\) el coste de su marca \(i\). La columna debe pagar

\[
A+P-\left\lfloor 6(P-a_i)/7\right\rfloor.
\]

Su coste cabe en \(T\) exactamente cuando \(7A+P+6a_i\le7T\). Dados \(m\ge P\) y \(b\ge A+m\), basta \(b\le T\). En los vértices que incumplen esta comparación, bastan unos créditos \(g_i\) tales que \(b\le T+g_i\) y \(7g_i+6a_i\le6m\) en cada marca admitida. La segunda comparación se deduce de \(a_i\le a'_i\le m\) y \(g_i=\lfloor6(m-a'_i)/7\rfloor\).

Para proponer \(b\) se toma el máximo de los 280 costes almacenados antes de excluir columnas. Se comprueba externamente que coincide con el importe sin crédito. Para \(g_i\) se toma la diferencia entre este máximo y el coste almacenado de la columna. Se coteja cada diferencia con el crédito calculado por el motor original. Los siguientes índices empiezan en cero.

| Marca de 7 | Celda de 135 | Celda de 225 | Marcas admitidas | Vértices con \(b>T\) | Comparaciones |
|---:|---:|---:|---:|---|---:|
| 11 | — | — | 271 | 47 | 271 |
| 151 | — | — | 273 | 44, 47, 55 | 819 |
| 207 | 3 | 1 | 266 | 47 | 266 |
| 207 | 3 | 11 | 258 | 47, 54 | 516 |
| 207 | 3 | 14 | 258 | 47, 54 | 516 |
| Total | | | 1 326 | 9 | 2 388 |

Con los techos individuales almacenados, exigir un crédito siempre que el coste de la columna sea menor que \(b\) afecta a 189 vértices de fila y a 50 130 combinaciones de marca y vértice. El techo común reduce esas comparaciones en aproximadamente un 95,24 %. Los cinco máximos de tarifa y la evaluación de la base siguen siendo necesarios en sus 700 vértices de fila.

## Alcance de Lean

`Discount24.lean` formaliza las identidades aritméticas y la suficiencia del control por vértice en `Slice.discharge_selected`. `DiscountData24.lean` verifica sobre cinco palabras de 140 pares, las máscaras de admisión y los créditos de nueve vértices que \(b\le T+g_i\) siempre que \(b>T\), con los recuentos de la tabla. La relación de las palabras con los datos originales se verifica externamente en `discount_data24.py`. Las cotas de los precios espaciales y los créditos del motor se comprueban externamente con `release24.py`. Las hipótesis sobre \(A,P,a_i,m\) se mantienen explícitas en el teorema.

## Reproducción

Con los archivos nuevos en `Lean/` y `exact/`, desde la raíz del repositorio de la revisión 23 y usando el mismo entorno que en el cálculo de las tres obligaciones posteriores, ejecutar

~~~sh
bash exact/compile.sh
python3 exact/release24.py .
python3 exact/discount_data24.py . --check
cd Lean
export LEAN_PATH=".:${LEAN_PATH:-}"
lean -s 131072 -o Discount24.olean Discount24.lean
lean -s 131072 -o DiscountData24.olean DiscountData24.lean
leanchecker --verbose Discount24
leanchecker --verbose DiscountData24
~~~

Estos dos módulos solo necesitan Lean 4.28.0 y su biblioteca estándar.
