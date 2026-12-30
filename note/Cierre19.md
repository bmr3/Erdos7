# Revisión 19 · Comparaciones de filas, columnas y bloques

**Resultado.** [Positive19.lean](../Lean/Positive19.lean) demuestra `OddCoverRows19.positive19 (r : Profile15) : PositiveTests r`. La cuantificación cubre los 39 perfiles, incluidos los 12 que no dependen del descuento. La prueba no requiere datos de una ejecución externa. La cota de diez primos sigue condicionada a las desigualdades de costes.

## Qué se ha reducido en el kernel

| Restricción sobre las 5 661 tablas de continuación | Máximos que hay que acotar | Marcas exteriores que hay que comparar |
|---|---:|---:|
| 140 vértices y 280 marcas por tabla | 792 540 | 221 911 200 |
| Sustitución de filas | 792 540 | 103 130 496 |
| Identificación de filas equivalentes del vértice | 550 368 | 73 297 728 |
| Concentración de la columna y el bloque, cuando procede | 550 368 | 53 186 676 |

Cada marca exterior determina una suma `rawShort` de 108 capas, con máximos internos y redondeos. Las cifras cuentan el tamaño de las familias de comparaciones. El ahorro de 168 724 524 marcas equivale al 76,03 % del total de partida. Quedan por demostrar los límites numéricos de las sumas conservadas.

[Combined19.lean](../Lean/Combined19.lean) prueba la equivalencia exacta

$$
\texttt{CostCaps17 rates16}\quad\Longleftrightarrow\quad
\texttt{Tables selection}.
$$

El segundo miembro pide cotas $B$ para cada comparación conservada y que su suma, el coste bajo de la marca indicada, el máximo alto y la cola entren en el presupuesto de cada grupo y vértice. El transporte de índices solo se aplica a las continuaciones. La revisión 18 ya permite usar un mayorante certificado del término alto para demostrar la dirección suficiente.

## Por qué pasan los 39 perfiles

Para masa positiva $a\in\{35,77,119,154\}$ el precio de la celda es

$$
C_a(n)=\left\lceil\frac{a}{154}F(n)\right\rceil+G(n),\qquad
F(n)=\sum_{i=1}^{16} f_i (n-i)_+,\qquad
G(n)=\sum_{i=1}^{16} g_i (n-i)_+ .
$$

[Coeff19.lean](../Lean/Coeff19.lean) comprueba directamente los dos libros de tarifas. Las cotas inferiores de sus coeficientes positivos son 8 070 para $f$ y 25 062 para $g$. Ambas se alcanzan. Los incrementos $X=F(n+t)-F(n)$ e $Y=G(n+t)-G(n)$ son no decrecientes en el punto de partida $n$. Si $X$ es positivo contiene al menos un coeficiente positivo.

El incremento de $C_a$ difiere de $aX/154+Y$ en menos de una unidad. Si $X=0$, el incremento es exactamente $Y$. Sean $n\le m$ y $a\le b$. Cuando $a<b$, la diferencia entre los multiplicadores es al menos 35. Si $Z=F(m+t)-F(m)>0$, basta $Z\ge9$ para absorber los dos errores, pues $35\cdot9>2\cdot154$. Cuando el segundo precio tiene factor cuatro, basta $3\cdot35\cdot9>5\cdot154$. Si $Z=0$, ambos incrementos descontados son cero. En el caso idéntico con el mismo punto de partida se usa la igualdad y la primera alternativa de `LocalTest.other`.

[Separation19.lean](../Lean/Separation19.lean) demuestra el control del redondeo con enteros. [Increment19.lean](../Lean/Increment19.lean) lo aplica a las sumas. El resultado `local19` vale para cualesquiera $L,U,D$ naturales y por tanto cubre las $39\cdot10\cdot2\cdot12\cdot9\cdot2\cdot3=505\,440$ pruebas positivas de la revisión anterior. La curva de masa cero se obtiene por monotonía. [Central19.lean](../Lean/Central19.lean) comprueba además las dos tarifas centrales, que son múltiplos de $(n-2)_+$.

## De la comparación de celdas a la sustitución de marcas

[Restricted19.lean](../Lean/Restricted19.lean) extiende los 207 mapas a los seis índices normalizados de los perfiles fijos. En los mapas generales quedan 2 408 opciones de fila entre los cinco valores de la fila del vértice. En los seis mapas normalizados quedan 63. El número total de marcas es

$$
(27\cdot2408+12\cdot63)\cdot 2\cdot28^2=103\,130\,496 .
$$

[Compressed19.lean](../Lean/Compressed19.lean) reordena las sumas de las capas comunes. [TransportPeak19.lean](../Lean/TransportPeak19.lean), [Fewer19.lean](../Lean/Fewer19.lean) y [Orbit19.lean](../Lean/Orbit19.lean) transportan simultáneamente el vértice y las elecciones internas. Se pueden identificar dos filas de la misma rama si sus cuatro masas coinciden. Se conserva la primera fila de cada clase. Quedan $28(27\cdot720+12\cdot18)=550\,368$ máximos.

Para dos celdas de una fila se mueve una carga $T$ de la primera a la segunda. Las cargas pasan de $(L+T,M)$ a $(L,M+T)$. [Pay19.lean](../Lean/Pay19.lean) compara el coste total y el coste con la mejor colocación adicional. [Weight19.lean](../Lean/Weight19.lean) y [Column19.lean](../Lean/Column19.lean) tratan los pesos de columna. Cuando el peso aumenta estrictamente, el posible error de una unidad en el incremento se absorbe porque el peso de partida es a lo sumo 16 y basta que un coeficiente descontado positivo sea al menos 80.

Una fusión sobre una celda ya cargada exige más cuidado. [Boundary19.lean](../Lean/Boundary19.lean) certifica tres fallos de la regla que permitiría fusionar con masas descontadas iguales. En cada ejemplo $2C_a(L+V)=C_a(L)+C_a(L+2V)+1$.

| Masa $a$ | Perfil residual en Lean | $L$ | $V$ |
|---:|---|---:|---:|
| 35 | `.inr (false,0)` | 2 | 5 |
| 77 | `.inr (false,2)` | 3 | 1 |
| 119 | `.inr (false,0)` | 1 | 1 |

La violación ya aparece en la suma ordinaria, antes de maximizar la carga adicional. [Transfer19.lean](../Lean/Transfer19.lean) y [Paths19.lean](../Lean/Paths19.lean) componen traslados válidos por filas. [Projection19.lean](../Lean/Projection19.lean) y [Geometry19.lean](../Lean/Geometry19.lean) verifican también las proyecciones en las que vuelve a quedar libre una de las dos coordenadas. Esas proyecciones llevan el factor $v$ y solo necesitan compararse para $v>0$.

## Cuándo bastan dos pares

En cada fila, una columna receptora debe tener masa 154 o superar estrictamente las masas de las otras tres columnas. Además debe evitar la columna del vértice y su bloque en ambas ramas. [Focus19.lean](../Lean/Focus19.lean) permite concentrar las cargas en esa columna manteniendo la rama del bloque original. Solo quedan dos pares posibles, uno por rama. [Select19.lean](../Lean/Select19.lean) conserva los 28 pares cuando no encuentra esa columna.

[PerfectCount19.lean](../Lean/PerfectCount19.lean) y [Count19.lean](../Lean/Count19.lean) verifican el recuento conjunto. Con cero, una, dos o tres columnas aptas antes de considerar el vértice, se retienen respectivamente 784, 394, 160 o 56 pares sumando sobre sus 28 posiciones. Tras aplicar el transporte de filas y contar las dos elecciones de rama, el total es $27\cdot1\,965\,532+12\cdot9\,776=53\,186\,676$.

## Búsqueda más amplia y límite actual

[Frontier19.lean](../Lean/Frontier19.lean) permite conservar representantes máximos bajo la clausura transitiva de los traslados geométricos. `fine19` demuestra la equivalencia con `Tables finer` y `finer_count` garantiza a lo sumo 53 186 676 comparaciones. [check_columns19.py](../exact/check_columns19.py) explora caminos por rama y obtiene **19 428 234** marcas tras el transporte. Ese recuento externo carece todavía de certificación en Lean. El código no se importa en las pruebas.

La vía hacia [rank_ten18](../Lean/Closure18.lean) aún necesita las cotas numéricas de continuación, el componente bajo y la suma en las 70 560 posiciones iniciales. También queda `Later18`, con los grupos intermedios, ordinarios y secundarios descritos en [Cierre18.md](Cierre18.md).

## Reproducción

Desde la raíz, ejecutar `bash checks/reproduce19.sh` para repetir los controles numéricos auxiliares. Para compilar el proyecto, ejecutar `cd Lean` y después `lake env bash check_all.sh`. Con los módulos disponibles, `lake env bash ../checks/batches19.sh` repite la verificación de los 24 módulos de esta revisión y las 30 consultas de axiomas.

Se conservan los registros de [LeanChecker](../logs/local19.log), [firmas y axiomas](../logs/audit19.log), [comprobaciones externas](../logs/reproduce19.log) y [controles de los datos y registros históricos](../logs/quick19.log).
