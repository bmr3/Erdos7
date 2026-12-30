# Las 199 cotas y los máximos sobre los vectores espaciales

La [auditoría](../logs/audit17.log) muestra las firmas y los axiomas. El resultado nuevo sobre los precios es incondicional. La aplicación a las coberturas de los enteros aún requiere `OddCoverVectors.Inner17`.

## De las fracciones a los precios

El índice de [Nonzero16](../Lean/Nonzero16.lean) enumera 27 perfiles normalizados, dos condiciones para el 7 y 16 posiciones. De las 864 entradas, 677 se anulan por el argumento de soporte de [Sparse16](../Lean/Sparse16.lean). Para las otras 187 se calcula una fracción natural con denominador positivo. La comparación con una entrada $(p,d)$ del libro se reduce a $n(d+1)\le pD$ para el valor calculado $n/D$. La elección de fracciones sin simplificación evita ejecutar un algoritmo de normalización en cada operación.

[Measure17](../Lean/Measure17.lean) identifica la transición racional con la esperanza real. Cuando el producto actual es $m$, la parte explícita incluye los exponentes admisibles $j<\lfloor 15/m\rfloor$. La masa restante se evalúa en el estado saturado 16. [Terminal17](../Lean/Terminal17.lean) separa el primer dígito positivo leído por la derecha y prueba `ev_part`. El factor $p/(p-1)$ para el último primo restituye la suma geométrica de las potencias. El corte en 16 es sobre el estado del producto. Se permiten exponentes arbitrarios.

[Light17](../Lean/Light17.lean) reúne cuatro comprobaciones con `decide +kernel`. Si $(a,b)$ es el par de índices empezando por cero, los predicados son $b\le4$, $b=5$, $b=6$ con $a<4$ y $b=6$ con $a\ge4$. Sus tamaños son 64, 48, 40 y 35. La prueba de cobertura usa que $b$ pertenece a `Fin 7`.

Las [residuales](../Lean/ResComplete17.lean) corresponden a dos valores en cada una de seis posiciones. Hay seis capas por posición, con 16 estados de producto y tres estados de exponente. [ResDP17](../Lean/ResDP17.lean) valida la transición para cada uno de los $6\cdot6\cdot16\cdot3=1728$ estados. [ResJoin17](../Lean/ResJoin17.lean) enlaza los extremos con la recurrencia real. El teorema `residual17_eq` da igualdad para las doce entradas.

[Rates17](../Lean/Rates17.lean) concluye `sparse17 : Sparse16`, `baseEstimates17 : BaseEstimates16` y `rates17` para los 39 perfiles. De ello se deducen `GoodArrays` y `ArrayCaps` para toda regla compatible con los pesos y controles declarados. [ResMass17](../Lean/ResMass17.lean) da las sumas de pendientes 1 377 820 778 para el control central y 4 199 226 373 para los tres juntos.

## Qué máximo se ha probado

Para una fila con valores enteros $A_i$ y reservas $R_i$, $0\le i<140$, el techo $u$ se caracteriza por

$$
120000 A_i\le u R_i\quad(0\le i<140),\qquad
(u-1)R_j<120000 A_j\quad\text{para algún }j.
$$

[Outer17](../Lean/Outer17.lean) comprueba estas dos condiciones y un testigo del mínimo de las reservas. [Read17](../Lean/Read17.lean) demuestra que cualquier techo válido es al menos $u$. Cada vector ocupa 140 campos de 64 bits. Las máscaras, los límites de los productos y el control de préstamos se demuestran en Lean sobre naturales. El empaquetado permite comprobar las 140 desigualdades con una resta.

| Grupo | Vectores | Menor techo uniforme | Testigo |
|---|---:|---:|---|
| Inicial sin descuento | 19 694 | 999 537 074 | $(5,150,47)$ |
| Inicial con descuento | 18 892 | 999 991 505 | $(2,207,11)$ |
| Intermedio | 209 | 999 988 013 | Clave 73 107 |
| Ordinario con pesos | 1 900 | 999 999 980 | $(3,187,49)$ |
| Secundario | 1 502 columnas antes de seleccionar | 999 999 610 tras la selección | $(207,3,14,235)$ |

Las dos primeras filas usan las [mezclas](Mezclas17.md) de 504 vectores de costes sobre las reservas calculadas en Lean. La [prueba de optimalidad](Redondeo17.md) verifica el entero anterior para cada uno de los 38 586 registros. Las otras filas suman 3 611 vectores, es decir, 505 540 pares. [DirectVectors17](../Lean/DirectVectors17.lean) verifica claves, mínimos y techos en el orden original. [WordReserves17](../Lean/WordReserves17.lean) identifica las reservas con las de los sitios y pesos correspondientes. [LeafFunds17](../Lean/LeafFunds17.lean) recorre las 107 filas secundarias y sus columnas. Para una fila de longitud uno, toda marca usa la posición cero.

La selección es esencial. [Extrema17](../Lean/Extrema17.lean) demuestra que 74 columnas superan $10^9$ y que el máximo sin seleccionar es 1 002 261 919. [Selected17](../Lean/Selected17.lean) prueba que el máximo bajo la relación `Chosen` es 999 999 610. En particular, para el código 207, cortes 3 y 14 y marca 235, el registro válido alcanza el techo. [GlobalCap17](../Lean/GlobalCap17.lean) reúne las ramas y prueba que el menor techo uniforme de estos datos es **999 999 980**, con margen de 20 unidades en la escala de $10^9$.

## El paso pendiente

La prueba anterior controla los numeradores de las tablas. Para usarlos como mayorantes hay que acotar los costes definidos a partir de los precios y las posiciones geométricas. El enunciado preciso es [Inner17](../Lean/Inner17.lean).

* En la rama inicial, `CostCaps17 rates16` compara `baseCostN` con los 504 vectores antes de mezclar. Son 70 560 posiciones de tabla.
* Para las 209 filas intermedias y 1 900 ordinarias, `DirectCap` compara `billN` con cada coste suministrado usando la regla y los pesos ya identificados.
* En las tres claves especiales, `LeafCaps` exige la misma dominación para la columna utilizada por cada elección válida. Las 1 502 columnas no son 1 502 obligaciones independientes de los cortes y las marcas.

[PriceCaps17](../Lean/PriceCaps17.lean) demuestra dos reformulaciones exactas. `base_iff` emplea el coste por capas y la pendiente central ya verificada. `bill_iff` permite dar un límite para la tarifa alta y uno para cada uno de los 39 perfiles, comprobar cada marca mediante `thresholdCheck` y sumar. En cada capa se puede usar la cota gruesa cuando basta. Para la refinada se conserva una misma celda durante toda la suma. Véanse [las proyecciones y las cotas parciales de la tarifa alta](Maximos17.md) y [los 280 códigos](Axis17.md).

La implicación demostrada es

$$
\mathrm{Inner17}\Longrightarrow\mathrm{Checks16}(\mathrm{rates16})
\Longrightarrow\mathrm{CoversLayouts}(\mathrm{rows})\Longrightarrow\omega(Q)\ge10
$$

para una cobertura de módulos impares, distintos y mayores que uno. No se ha construido un término de tipo `Inner17`. La cota de diez primos sigue abierta en esta formalización.

## Reproducción

Desde la raíz, `bash checks/reproduce17.sh` reconstruye los datos nuevos y contrasta los cálculos externos. Presupone los archivos de la revisión 16 contenidos en el repositorio. Para volver a calcular también las claves originales, usar antes `bash checks/reproduce16.sh`. Los generadores no se ejecutan dentro de Lean.

Con Mathlib instalada, `cd Lean` y `lake env bash check_all.sh` compilan en orden de dependencias. Tras compilar, `lake env bash ../checks/batches17.sh` vuelve a comprobar las declaraciones de esta revisión en ocho lotes. Para revisar únicamente firmas y axiomas, usar `lake env bash ../checks/audit17.sh`. Ejecutar los lotes secuencialmente reduce el consumo de memoria.
