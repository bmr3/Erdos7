# Revisión 21 · Qué queda de los máximos por capa

El teorema [rank_ten21](../Lean/Closure21.lean) sigue siendo condicional. Se refiere a familias finitas que cubren los enteros con módulos impares, distintos dos a dos y mayores que uno. El mínimo común múltiplo $Q$ puede tener exponentes arbitrarios. La conclusión que se busca es $10\leq\omega(Q)$.

## Las 96 capas ya calculadas

Cada continuación inicial tiene dos ramas $b$ y 108 pares $(u,v)$ con $0\leq u<12$ y $0\leq v<9$. Para una rama fija se puede maximizar la marca auxiliar en cada capa cuando la posición no está en `selected20`. La suma conserva el mismo $b$. Para hacer más pequeña la tabla se separan las dependencias de las coordenadas del vértice. Con $u>0$ desaparece la dependencia de la fila residual y con $v>0$ desaparece la del par columna y bloque.

| Capas por rama | Máximos que usa el control externo | Prueba de sus valores |
| --- | ---: | --- |
| $u>0, v>0$ | 996 336 | [layer_exact y tail_exact](../Lean/TailInner21.lean) |
| $u=0, v>0$ | 314 496 | [row_layer_exact](../Lean/RowExact21.lean) y [rows_exact](../Lean/RowClose21.lean) |
| $v=0$ | 3 673 524 | Pendiente en Lean |

El recuento de máximos usados excluye entradas que solo consultaría la selección de marca común. Las pruebas de las dos primeras filas cubren también entradas adicionales. En particular, se comprueban las cinco filas residuales. Hay $27\cdot207+12\cdot6=5661$ pares de perfil y plan, y el número de máximos interiores es $5661\cdot2\cdot88$. La fracción $96/108$ cuenta tipos de capa. La última fila retiene más coordenadas y concentra la mayor parte de la evaluación.

### Cómo se certifican los máximos

[Price21](../Lean/Price21.lean) identifica los 39 perfiles con sus tarifas redondeadas para cada masa y cada carga hasta 140. Para una marca $s$, una celda $z$ y su carga inicial $n_z$, el candidato es

$$
\sum_z P_z(n_z) +
\max_z\big(P_z(n_z+(u+1)(v+1))-P_z(n_z)\big).
$$

Las celdas inactivas tienen precio cero. Se toma el máximo sobre $s$ y se redondea hacia arriba **antes** de sumar las capas. [CheckOffer21](../Lean/CheckOffer21.lean) verifica tanto la base como el incremento. La prueba [score_actual](../Lean/MatchInner21.lean) enlaza estos datos con la definición de candidato. Para una fila se verifica también su factor de peso, que cambia con la celda.

[Wide21](../Lean/Wide21.lean) prueba la semántica de los campos de 128 bits de un natural. No se presupone que las sumas, las restas ni las comparaciones actúen por separado en cada campo. Los lemas exigen cotas que impiden interferencias. En [Round21](../Lean/Round21.lean) se usa $R=2^{84}$ y $k=\lfloor R/d\rfloor$. Para $0\le x<2^{44}$ y $1\le d\le 2^{40}$ se verifica

$$
\left\lceil x/d\right\rceil=
\left\lfloor (kx+R-1)/R\right\rfloor.
$$

En efecto, $kx\le R\lceil x/d\rceil$. Para la desigualdad contraria, si $q$ es el miembro derecho, $kx\le Rq$ y $(R\bmod d)x<R$. Por tanto $Rx<R+dRq$, lo que implica $x\le dq$. El cálculo funciona también cuando $x$ es múltiplo de $d$.

[columns_iff](../Lean/RowClose21.lean) da la equivalencia exacta entre `Separate A` y `Columns A` para cualquier presupuesto $A$. Ahora solo se evalúan la esquina y las once capas de columna. [ColumnSize21](../Lean/ColumnSize21.lean) cuenta 43 290 540 candidatos si se materializan todas esas tablas. El [control externo](../logs/reproduce21.log) cuenta 43 159 548 al omitir las entradas usadas exclusivamente por la marca común.

## Una obstrucción demostrada

[needs_common](../Lean/NeedCommon21.lean) prueba que el perfil de índice cero, grupo 2559, vértice 50, está en la selección. En la rama 1, las contribuciones de fila e interior son 294 405 678 y 219 283 055. La esquina y las once columnas aportan al menos 648 101 362. Para obtener esta última cota inferior bastan dos marcas explícitas, una hasta $u=3$ y la otra desde $u=4$.

El total independiente es al menos 1 161 790 095. El presupuesto es a lo sumo 1 094 251 379. El exceso demostrado es al menos **67 538 716**. Así queda descartado aplicar la relajación independiente en todas las posiciones manteniendo el presupuesto actual. Este ejemplo no excluye otros presupuestos o una restricción intermedia de las marcas.

## Las dos premisas

[Initial21](../Lean/Closure21.lean) contiene cuatro obligaciones. [FinalSum21](../Lean/FinalSum21.lean) ya demuestra que la suma de los presupuestos cabe en el techo en los 70 560 vértices. [HighSum21](../Lean/HighSum21.lean) certifica la tarifa alta. Las [esquinas](../Lean/LowEdges21.lean) y las [504 colas](../Lean/TailClose21.lean) de la tarifa baja también están pagadas.

| Campo | Pendiente de certificación |
| --- | ---: |
| lowRows | 2 520 cotas |
| lowCols | 14 112 cotas |
| common | 200 262 comparaciones en el control externo |
| columns | 878 094 comparaciones de rama en el control externo |

La auditoría [audit21.py](../exact/audit21.py) lee los presupuestos suministrados, aplica los mínimos por órbita y comprueba las dos ramas. Se obtuvieron 439 047 igualdades en las 878 094 comparaciones. Las 2 808 posiciones seleccionadas exceden sus presupuestos si se elimina la restricción de marca común. Con la restricción se obtuvieron 2 853 igualdades y el menor margen positivo fue una unidad. La auditoría reutiliza el motor de la revisión 20 e incorpora controles de las marcas retenidas antes del redondeo. Es evidencia computacional externa.

[Later21](../Lean/Closure21.lean) conserva las 21 000 comparaciones intermedias, 253 988 ordinarias y las cotas agrupadas para 199 920 posiciones secundarias. Para las intermedias ya se probaron los interiores de las dos tarifas centrales y las 29 260 esquinas de la baja antes de identificar filas. La [reducción intermedia](../Lean/MiddleCornerProof21.lean) mantiene las alternativas refinadas, las continuaciones y los demás sumandos. El recálculo externo de los 29 260 costes completos pasó, incluidas las 21 000 comparaciones reducidas. El certificado Lean de las cuentas completas sigue pendiente.

## Reproducción

Desde la raíz, ejecutar `bash checks/reproduce21.sh` para regenerar y contrastar los datos con Python, NumPy y C++17. Con las dependencias instaladas, desde `Lean` ejecutar `lake env bash check_all.sh` para compilar la cadena. Si ya se dispone de los módulos compilados, `lake env bash ../checks/batches21.sh` repite los lotes nuevos con LeanChecker. La [auditoría](../logs/audit21.log) muestra las hipótesis y los axiomas transitivos. Los recuentos de [check_logs14.py](../checks/check_logs14.py) comprueban la cobertura de los registros archivados.
