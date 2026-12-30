# Cota de diez primos · revisión 18

El objetivo es $10\leq\omega(Q)$ para una cobertura finita de los enteros por clases de congruencia, con módulos impares mayores que uno y distintos dos a dos. Aquí $Q$ es su mínimo común múltiplo. **La conclusión sigue condicionada.** La formulación no impone límite a los exponentes.

## El término alto de la rama inicial

La tarifa es $36\,032\,716(n-2)_+$. [Bands17](../Lean/Bands17.lean) domina el máximo original de 280 marcas por el máximo de 24 clases. Cada clase recuerda dos ramas, un tipo de columna y un lado del bloque. Las multiplicidades son $2\cdot2\cdot3\cdot2=24$. Si $T_{s,j}(p)$ es la suma de las capas de una clase y $H_s(p)$ la cota guardada, [SharpHigh18](../Lean/SharpHigh18.lean) da dos resultados distintos.

* `all_tight` demuestra $\max_{j<24} T_{s,j}(p)=H_s(p)$ para las seis formas y los 140 vértices de cada una.
* `high_certified` demuestra $\mathrm{rawPeak}_{s,\rm alta}(p)\leq H_s(p)$ para el coste original. Esta dirección basta para pagar el término alto. La igualdad con la búsqueda de 280 marcas se ha contrastado externamente.

La [primera cota por marginales](Maximos17.md) coincidía con el cálculo de referencia en 400 de 840 entradas. Los nuevos límites coinciden en las 840. Se conservan las 108 capas, el redondeo dentro de cada capa, y una misma clase para las cuatro partes de su suma. Maximizar independientemente cada parte pierde precisión en 248 entradas según la comprobación externa.

### Qué verifica el kernel

1. [BandsCalc18](../Lean/BandsCalc18.lean) evalúa los pesos sobre una lista de celdas. [Match18](../Lean/Match18.lean) identifica las sumas y los máximos de esa lista con los de la forma geométrica. Se comprueban igualdad de conjuntos y ausencia de duplicados.
2. [Cached18](../Lean/Cached18.lean) usa 32 campos de diez bits por configuración. [ReadTiles18](../Lean/ReadTiles18.lean) comprueba los campos decodificados contra los cálculos y demuestra por qué bastan $140+5+2(28+1)=203$ configuraciones por forma. La comparación se hace después de decodificar cada campo.
3. Los módulos `TightA18` a `TightF18` verifican 1 218 configuraciones y 144 clases. Por clase se comparan los $140+5+28+1$ enteros de las cuatro partes con sus sumas y se comprueban los 140 límites. [Attain18](../Lean/Attain18.lean) y [Winners18](../Lean/Winners18.lean) verifican la existencia de una clase que alcanza cada límite.
4. [Closure18](../Lean/Closure18.lean) usa la desigualdad anterior en la suma inicial. El generador Python y las bibliotecas de C++ solo proponen datos. En los módulos numéricos se usa `decide +kernel`.

## Comparaciones que quedan

### Primera condición · Initial18

Para $g\in\mathrm{groups17}$ y vértice $p$, el objetivo suficiente es

$$
L_g(p)+H_{\lfloor g/560\rfloor}(p)
+\sum_{r} B_{r,\mathrm{address18}(g,r)}(p)+\mathrm{cola}(g)
\leq \mathrm{ceilingCost}(g,p).
$$

* $L_g$ debe dominar `rawShort` para la marca baja prescrita en el grupo. Hay 504 grupos y 140 vértices, en total 70 560 posiciones.
* $B_{r,j}$ debe dominar `continuation18 j r`. [Discount18](../Lean/Discount18.lean) prueba que para los 27 perfiles sensibles al descuento basta un representante de cada patrón de multiplicadores activos. Hay 13, 20, 29, 62, 57 y 26 representantes por forma, 207 en total. En los otros 12 perfiles basta la forma. Así, $27\cdot207+12\cdot6=5\,661$ tablas sustituyen a $39\cdot504=19\,656$. Quedan 792 540 posiciones de máximos de continuación. La cifra mide el tamaño de las tablas, no el número de operaciones.
* Hace falta verificar la suma de esas cotas en las 70 560 posiciones. Su coste alto ya tiene demostración y la cola usa la masa certificada de 1 377 820 778. El script [reduced18.py](../exact/reduced18.py) separa los dos tipos de perfiles y reconstruye externamente los 70 560 costes originales, las 840 reservas y las 840 cotas altas.

La equivalencia `tables18_iff` es exacta, conservando el máximo alto original. Su sustitución por la cota certificada da la implicación `initial18_sound`. No se requiere probar la implicación inversa para cerrar la cota de diez primos.

### Segunda condición · Later18

[Later18](../Lean/Later18.lean) fija el sitio de cada comparación directa y empareja cada registro ordinario con sus propios pesos. [LeafList18](../Lean/LeafList18.lean), [LeafKeys18](../Lean/LeafKeys18.lean) y [LeafReduce18](../Lean/LeafReduce18.lean) llevan la selección de marcas secundarias a columnas concretas.

| Familia | Índices | Comparaciones sobre vértices |
|---|---:|---:|
| Intermedias | 209 | 29 260 |
| Ordinarias | 1 900 | 266 000 |
| Secundarias seleccionadas | 1 428 | 199 920 |
| Total | 3 537 | 495 180 |

Las 74 columnas descartadas se cubren mediante las alternativas seleccionadas. En 28 columnas sin marca se usa el coste sin descuento como mayorante para toda la elección. En [Grouped18](../Lean/Grouped18.lean) los 107 registros secundarios requieren 14 980 presupuestos comunes. Para cada registro y vértice se elige un mayorante $m$ del pico alto y un presupuesto $b$ para la base más $m$. En las columnas cuya cota $A_k$ sea menor que $b$ falta acreditar $b\leq A_k+\mathrm{rebaja}(m,k)$. Esta reformulación conserva la dependencia de la marca y de los cortes. Los 14 980 presupuestos sustituyen parte del trabajo en las 199 920 posiciones.

## Una poda para las continuaciones

[Prune18](../Lean/Prune18.lean) prueba un criterio local que permite descartar filas. Para comparar una fila $i$ con otra $j$ se agrupan las dos celdas en cada columna. Se comparan tanto la suma de las dos cargas como esa suma más el máximo de los dos incrementos por una colocación adicional. Fuera de la pareja las cargas coinciden. Si la mejor colocación original pertenece a la pareja, la segunda comparación paga esa colocación. Si está fuera, basta la primera. Así se evita suponer convexidad después del redondeo.

El teorema `OddCoverRows18.prune` da igualdad del máximo restringido y el original bajo `CoversRows`. Para cada fila eliminada se escoge una misma sustituta antes de cuantificar las capas. [Plan18](../Lean/Plan18.lean) prueba en el kernel que los 207 mapas corresponden a los representantes y retienen **2 408 de 5 175** opciones de fila. Cada imagen es una fila conservada de la misma rama, distinta de la fila residual cuando hay sustitución. Sus multiplicadores por columna dominan a los de la fila descartada, asignando cero a las celdas ausentes.

[Six18](../Lean/Six18.lean) reduce la prueba de precios por pareja de filas y columna a las seis posibilidades $L=1+b+(v+1)k$ con $b\in\{0,1\}$ y $k\in\{0,1,2\}$. Sean $X,Y$ los precios ponderados de las dos celdas, $I_Z(t)=Z(t+u+1)-Z(t)$, $J_Z(t)=Z(t+D)-Z(t)$ y $D=(u+1)(v+1)$. Las restas en Lean son sobre naturales. Con la monotonía en los puntos indicados por `LocalTest`, bastan

$$
I_X(L)\le I_Y(L),\qquad J_X(L+u+1)\le J_Y(L+u+1),
$$

$$
J_Y(L)\le J_X(L)\quad\text{o bien}\quad I_X(L)\le I_Y(L+D).
$$

La última disyunción trata el caso en que la colocación adicional original ya se encontraba en la fila que va a recibir la marca. `LocalTest.scale` permite quitar un factor natural común a ambos precios.

[UsePlan18](../Lean/UsePlan18.lean) conecta los mapas con `rawPeak` bajo `PriceTests`. [Curves18](../Lean/Curves18.lean) demuestra que bastan las comparaciones para cuatro multiplicadores positivos $35,77,119,154$ y dos factores relativos $1,4$. La curva de una celda ausente es cero y se resuelve por monotonía. El resultado `reduce_continuation` identifica el máximo restringido con el original si se demuestra `PositiveTests r`.

Para las 39 continuaciones eso da $39\cdot10\cdot2\cdot12\cdot9\cdot2\cdot3=505\,440$ comparaciones locales antes de otras simplificaciones. El script [check_rows18.py](../exact/check_rows18.py) realiza 531 360 pruebas locales sobre los 41 precios de referencia, incluidos los dos centrales. Falta comprobar `PositiveTests` en Lean para los perfiles que utilicen la poda. Esto solo reduce el dominio de búsqueda. Aún hay que calcular y certificar los máximos restringidos. También se puede probar la cota directamente sin la poda.

## Alcance de los experimentos

Los recuentos de [check_first18.py](../exact/check_first18.py) y [check_groups18.py](../exact/check_groups18.py) exploran otras restricciones a las marcas que se pueden maximizar. Se conservan para orientar el siguiente cálculo. Ninguna de estas dos podas interviene en la prueba de `rank_ten18`.

## Reproducción

Desde la raíz, con las dependencias instaladas, ejecutar `bash checks/reproduce18.sh` para los controles externos. El script parte de los datos de la revisión 17. Para la reconstrucción de Lean usar `cd Lean` y `lake env bash check_all.sh`. Con los módulos compilados, `lake env bash ../checks/batches18.sh` vuelve a verificar las declaraciones nuevas y `lake env bash ../checks/audit18.sh` examina las firmas y dependencias. Los seis bloques numéricos se pueden repetir por separado. Es preferible procesarlos secuencialmente si hay poca memoria.

El teorema `OddCoverVectors.rank_ten18` conserva las dos premisas `Initial18` y `Later18`. Un informe de axiomas limpio revisa las dependencias del término condicional y deja visibles esas premisas en su tipo.
