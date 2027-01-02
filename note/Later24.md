# Las tres comprobaciones posteriores

El programa `later24.py` contrasta las tres obligaciones numéricas de `OddCoverClosure21.Later21` con los enteros originales del commit `e5b4087396bad5dd646e35f308b9ece6db97c555` de [bmr3/Erdos7](https://github.com/bmr3/Erdos7/tree/e5b4087396bad5dd646e35f308b9ece6db97c555). Este control es externo al kernel. Reutiliza los motores de precios y las dos evaluaciones espaciales del repositorio. El nuevo programa reconstruye el problema a evaluar a partir de los literales de Lean, sin consultar los archivos de cálculo JSON, JSONL o CSV. El segundo programa, `contrast24.py`, vuelve a calcular directamente en NumPy una muestra de ambas evaluaciones.

## Datos de entrada

Cada entrada de `VectorA17` a `VectorL17` contiene una palabra de 140 campos de 64 bits. Se comprueban los 21 bits inferiores de reserva, los 37 bits de coste y los seis bits superiores nulos, incluidos los testigos del máximo y del mínimo. Las 209 entradas intermedias usan solo el segundo tope con peso 1000. Las 1 900 entradas ordinarias se emparejan en orden con las cinco listas `Ordinary*Reserve13`. El identificador es \((280s+j)140+v\) con forma \(s\), marca \(j\) y vértice inicial \(v\). Las 107 entradas secundarias se emparejan con `ProjectionReserve13` y `TerminalReserve13`. Sus 1 502 columnas corresponden, en orden, a las claves de `LeafData16`, con índice de columna a partir de cero. Se comprueba la coincidencia de las claves, el coste máximo redondeado y la reserva mínima.

Cada peso se lee de un campo de diez bits en la posición \(30z+10k\) con celda activa \(z\) en orden por fila y luego por columna, y tope \(0\le k<3\). Se comprueba que la suma de los tres pesos no excede 1000 en cada celda. Para cada forma se excluyen el bloque y la celda señalada. El código de bloque entre los siete restantes se obtiene comprimiendo el orden lexicográfico de rama y columna. Los cuatro indicadores de una marca de código \(140b+28r+7c+d\) registran coincidencias con la rama, fila, columna y bloque de cada celda. Las eliminaciones horizontales y verticales son los enteros de `Layer16.x6` y `Layer16.y20` en los tres estados. La reserva se vuelve a calcular por producto de longitudes, con descuento mixto 105, 65 o 41 según el estado.

## Correspondencia de los importes con el cálculo de Lean

Para cada tope que se usa en al menos una celda, se suman sus pendientes al coste de cola. Si \(C_{k,0}(n)\) y \(C_{k,1}(n)\) son las curvas enteras anteriores al descuento de la tarifa evaluada en \(n\), con \(d_k=203-49k\), se suma para cada celda

\[
\left\lceil\frac{w_{z,k}\big((d_k-\max(0,42x_z+6y_z-49k))C_{k,0}(n)+d_k C_{k,1}(n)\big)}{1000 d_k}\right\rceil.
\]

Aquí \(x_z,y_z\) cuentan coincidencias con las marcas de 7 y 49. El último recuento vale cero en ausencia de una marca de 49 fijada en la regla de precios. Las dos primeras tarifas tienen \(C_{k,0}=0\). La fórmula redondea después de sumar las bisagras de cada tope, como en `Hinge16`, `FirstRates16` y `MixRates16`. El programa `exact/book16.py --check` reconstruye las curvas con otra recurrencia y las contrasta con `Book16.lean`. Para \(n\) celdas y pendiente total \(M\) el importe de cola es

\[
\left\lceil M\,\frac{(8n+239+42\cdot12)5^9+(8n+239+76\cdot9)3^{12}}{8\cdot3^{12}5^9}\right\rceil,
\]

la expresión de `Edge16.tailBill`. Usar solo los topes positivos reproduce `Inner17.used` incluso si una fuente tiene un vector entero de pesos nulos para un tope.

Para cada capa \((u,v)\), \(0\le u<12\), \(0\le v<9\), sea \(D=(1+u)(1+v)\). El primer cálculo suma los precios ponderados en la carga de `Inc16.base` y agrega el mayor incremento por \(D\) unidades sobre una celda. Con la rama fija, las ocho proyecciones dejan libres o fijan la fila, la columna y el bloque. Su multiplicidad es el producto de \(u,v,v\) para las coordenadas libres, respectivamente. Se suma, se divide por \((u+1)(v+1)^2\operatorname{denX}(u)\operatorname{denY}(v)\) y se redondea hacia arriba en cada capa. Esto es `Choices16.coarse` con `Weighted16.first`. En el estado cero, \(x\le 3\) permite dividir por dos el numerador y el denominador de la capa \(u=1\), como en `coarse16.cpp`. Tras la primera eliminación adicional se usa `pre12.cpp`, que conserva el recorte en esa capa.

El segundo cálculo, en `multirow12.cpp`, usa la carga de `Inc16.restLoad`. Para cada celda distinguida \(z\), se suma al coste inicial el máximo entre su incremento por \(D\) unidades y su incremento por una unidad más el mayor incremento por \(D-1\) unidades en cualquier celda. Se maximiza sobre las posiciones auxiliares, se divide por \(\operatorname{denX}(u)\operatorname{denY}(v)\), se redondea hacia arriba en cada capa y se suman las 108 contribuciones manteniendo \(z\) fijo. Solo al final se maximiza sobre \(z\), como exige `Choices16.refined`. Las claves de caché separan la esquina, la fila, la columna y el interior. Cuando \(v>0\) el peso vertical es constante. La coordenada horizontal se mantiene también en las capas positivas que pueden requerir el recorte de \(u=1\).

Para cada marca se toma el mínimo de los dos cálculos. El primero ya es una cota superior. En un máximo basta refinar marcas cuyo primer cálculo supera el mejor mínimo ya encontrado. Si es necesario un descuento, se refinan las 280 marcas de la tarifa alta. Cuando ya se satisface el menor presupuesto de un vértice se puede omitir cualquier refinamiento posterior y conservar la cota sin descuento. La comparación con todas las columnas se hace también en esos vértices.

Las cargas consultadas, con el incremento mayor incluido, son a lo sumo \(1+1+12+9+9+108=140\). El programa exige precios crecientes en sentido amplio y acotados por \(4\cdot10^{11}\), con pesos de capa a lo sumo 64. Incluso con veinte celdas, dos incrementos y el producto de las multiplicidades de las proyecciones, \(22\cdot64\cdot4\cdot10^{11}\cdot12\cdot9^2+3^{12}5^9\cdot12\cdot9^2<2^{63}\). Cada una de las 108 capas después de dividir tiene coste a lo sumo \(22\cdot64\cdot4\cdot10^{11}/120+1\). La suma sobre 41 perfiles y todas las capas también cabe en un entero con signo de 64 bits. Los cocientes de cola se calculan con enteros de precisión arbitraria.

## Las tres comparaciones

1. **Intermedias.** Se comprueban los 95 interiores de la tarifa baja. Para la alta se sustituye el importe de las 88 capas interiores por el techo de `HighInterior21.ceiling`, incluidos los 81 valores específicos, antes de comparar con la segunda cota. En las capas interiores de ambas tarifas, el precio central es proporcional a \((n-2)_+\). El incremento máximo se alcanza en una celda con al menos una coincidencia porque los pesos son constantes y existe una celda tocada. Esto da la fórmula de `prefix_high21.interior`, donde también se comprueba cada proyección de la expresión afín. En la esquina baja la suma de \((n-2)_+\) conserva solo las celdas con más de una coincidencia y el incremento de una unidad conserva el mayor peso entre celdas con al menos una. De ahí la igualdad con la esquina de `MiddleCornerProof21`.
2. **Ordinarias.** Para ambas listas directas se recorren todos los vértices y se forma cada clase por igualdad de rama, indicador de fila incompleta, indicadores de las filas marcadas y del vértice inicial, y pesos de todas las columnas. La fila con la celda ausente solo se identifica consigo misma. Se compara el coste del menor representante con el menor de los techos de su clase en cada una de las 28 coordenadas restantes. Es el criterio de `DirectRows20.classCap`.
3. **Secundarias.** La tarifa alta se evalúa con todas sus marcas cuando hace falta un descuento. Para cada vértice sean \(m\) el máximo de esas cotas y \(b\) la suma común incluido \(m\). El precio debido para la columna \(k\) está acotado por \(b-\lfloor 6(m-a_k)/7\rfloor\), donde \(a_k\) es la cota con su marca. En efecto, el coste ajustado es creciente tanto en el máximo como en la cota marcada. Si se evita el refinamiento por suficiencia del presupuesto se toma \(m\) igual al máximo inicial y se usa el importe sin descuento. En ese caso tampoco se exige crédito en `Grouped18`. Para filas con una columna y marca oculta se conserva el coste íntegro. Se comparan incluso las 74 columnas excluidas con sus respectivos techos. Solo se admiten para la cobertura las 1 428 columnas cuyos techos redondeados cumplen los límites 999 997 184, 999 975 870 y 999 999 610 para las marcas 11, 151 y 207, respectivamente. La cobertura de las \(3\cdot16\cdot16\cdot280\) asignaciones se exige exactamente una vez.

## Reproducción

Desde la raíz del repositorio fijado, con ambos programas nuevos en `exact/`, Python 3 con NumPy, compilador C++17 y sistema POSIX con `fork`, ejecutar con las aserciones activas.

~~~sh
bash exact/compile.sh
python3 exact/book16.py --check
python3 exact/offset16.py --check
python3 exact/later24.py . --jobs 3
python3 exact/contrast24.py .
python3 exact/negative_later24.py .
~~~

El contraste adicional conserva las 280 marcas de la tarifa alta en cinco vértices y evalúa ambas cotas, sin poda de marcas ni cachés de capas, sobre los mismos precios y la misma geometría. El cálculo de los dos programas sigue siendo externo. Los teoremas de Lean que usan estas desigualdades continúan necesitando sus correspondientes términos de prueba.

El control negativo altera solo copias en memoria. Se prueban bits de relleno, un testigo de reserva equivocado, la desaparición del coste de un vértice no crítico, una unidad de reserva añadida y un límite de admisión alterado. Las dos alteraciones de los valores de vértice conservan los extremos publicados. La verificación del coste y de la reserva por vértice permite detectarlas.

## Resultado del recálculo

| Grupo | Registros | Pares de origen | Comparaciones exigidas | Igualdades del recálculo |
|---|---:|---:|---:|---:|
| Intermedio | 209 | 29 260 | 21 000 | 21 000 |
| Ordinario | 1 900 | 266 000 | 253 988 | 253 988 |
| Secundario | 107 | 210 280 | 199 920 | 90 782 |
| Total | 2 216 | 505 540 | 474 908 | 365 770 |

Pasaron las 474 908 comparaciones, las 215 040 asignaciones secundarias, los cinco controles negativos y la muestra de 1 400 marcas altas. Las igualdades se refieren al mayorante calculado con parada temprana y al techo almacenado. Al refinar más o al cambiar el techo puede variar ese recuento. En particular, los 21 580 descuentos necesarios en esta ejecución se refieren a la base recalculada con los topes usados y a los límites por columna. El recuento de 50 130 en el estudio del techo común parte del máximo de los costes almacenados en cada una de las cinco filas que tienen 280 marcas. Los dos recuentos emplean bases distintas.
